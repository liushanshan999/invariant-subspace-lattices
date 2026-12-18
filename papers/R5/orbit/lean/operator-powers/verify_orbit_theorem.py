"""Check the orbit realization theorem and its local import closure in a fresh directory."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from verify_join_limit import ALLOWED, REVISION, clean, require


HERE = Path(__file__).resolve().parent
DEFAULT_MATH = HERE.parent / '.tooling/as-formal/mathlib'
ENTRY = 'OrbitTheorem'
TARGET = 'OrbitSeq.realization'
EXPLICIT = 'OrbitSeq.explicit'
OUTPUT = HERE / 'orbit-theorem-lean.json'
NAME = r"[\w.']+"
FORBIDDEN = re.compile(
    r'\b(?:sorry|admit|sorryAx|axiom|axioms|unsafe|implemented_by|native_decide|'
    r'ofReduceBool|ofReduceNat|extern|run_tac|run_cmd|opaque|postulate|'
    r'assume|elab|macro|macro_rules|initialize|addDecl|addAndCompile)\b')
REPORT = re.compile(r"^'(" + NAME + r")' (?:depends on axioms:\s*\[([^\]]*)\]"
                    r"|does not depend on any axioms)$", re.M)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def source_text(data):
    """The proof files use nested block comments and end-of-line comments."""
    text = data.decode('utf8').replace('\r\n', '\n')
    # Avoid interpreting comment markers inside strings as comment delimiters.
    # These proofs need no strings other than the historical notation below.
    quoted = re.findall(r'"[^"\n]*"', text)
    require(all('/-' not in s and '--' not in s and '-/' not in s for s in quoted),
            'Comment marker inside a string')
    while '/-' in text:
        text, count = re.subn(r'/-((?!/-|-/).)*-/', ' ', text, flags=re.S)
        require(count, 'Unbalanced block comment')
    return re.sub(r'--[^\n]*', ' ', text)


def dependencies(data):
    text = source_text(data)
    imports = re.findall(r'^import ([\w.]+)[ \t]*$', text, re.M)
    require(imports and len(imports) == len(re.findall(r'\bimport\b', text)),
            'Expected one module per import directive')
    return imports


def inspect_source(name, data):
    text = source_text(data)
    audit = re.findall(r'^#print axioms (' + NAME + r')[ \t]*$', text, re.M)
    blocked = FORBIDDEN.findall(text.replace('#print axioms ', ''))
    require(not blocked, f'{name}: unexpected source tokens {blocked}')
    # `constant : ...` is a field of Triangle; `constant name ...` is forbidden.
    require(not re.search(r'(?<!\.)\bconstants?\s+(?!\s*:)\w', text),
            f'{name}: constant declaration')
    require(text.count('set_option') == 1 and '\nset_option autoImplicit false\n' in text,
            f'{name}: unexpected elaborator options')
    public, private, scopes = [], [], []
    for line in text.splitlines():
        if line.startswith('namespace '):
            scopes.append(line.split()[1])
        elif re.match(r'^(?:noncomputable )?section\b', line):
            scopes.append('')
        elif re.match(r'^end\b', line):
            require(scopes, f'{name}: unexpected end')
            scopes.pop()
        elif m := re.match(r'^[ \t]*(private )?(?:theorem|lemma) (' + NAME + r')(?:\s|$)', line):
            decl = '.'.join([s for s in scopes if s] + [m[2]])
            (private if m[1] else public).append(decl)
    require(len(re.findall(r'\b(?:lemma|theorem)\b', text)) == len(public) + len(private),
            f'{name}: unsupported declaration syntax')
    require(public or private or re.search(r'^(?:structure|def|abbrev|inductive) ', text, re.M),
            f'{name}: empty module')
    require(len(audit) == len(public) and all(d == a or d.endswith('.' + a)
            for d, a in zip(public, audit)), f'{name}: wrong #print order: {public} / {audit}')
    return public, private


def parse_reports(name, stdout, expected):
    reports = REPORT.findall(stdout)
    actual = [decl for decl, _ in reports]
    require(actual == expected, f'{name}: incomplete or reordered reports: {actual} vs {expected}')
    result = {}
    for decl, raw in reports:
        axioms = [a.strip() for a in raw.split(',') if a.strip()]
        require(set(axioms) <= ALLOWED, f'{name}: {decl} depends on {axioms}')
        result[decl] = axioms
    return result


def check_module(name, src, row):
    public, _ = inspect_source(name, src)
    require(row['exitCode'] == 0 and 'sorryAx' not in row['stdout'] + row['stderr'],
            f'{name}: Lean did not check the proof')
    row['axioms'] = parse_reports(name, row['stdout'], public)
    row['checkedDeclarations'] = public


def closure(roots):
    sources = {}
    graph = {}

    def visit(name):
        if name in graph:
            return
        require(name not in sources, f'Circular import through {name}')
        require(re.fullmatch(r'[A-Za-z]\w*', name), 'Unexpected local import: ' + name)
        src = (HERE / (name + '.lean')).read_bytes()
        sources[name] = src
        deps = [d for d in dependencies(src) if not d.startswith('Mathlib.')]
        for dep in deps:
            visit(dep)
        graph[name] = deps

    for name in roots:
        visit(name)
    return sources, graph


class Build:
    def __init__(self, math):
        self.math = math.resolve()
        clean(self.math)
        env = os.environ.copy()
        env.pop('LEAN_PATH', None)
        env.pop('LEAN_SRC_PATH', None)
        bin_dir = HERE.parent / '.tooling/lean-4.22.0-windows/bin'
        if bin_dir.is_dir():
            env['PATH'] = str(bin_dir) + os.pathsep + env['PATH']
        lake = bin_dir / 'lake.exe' if (bin_dir / 'lake.exe').is_file() else 'lake'
        prefix = subprocess.check_output([lake, 'env', 'lean', '--print-prefix'],
                                         cwd=self.math, env=env, encoding='utf8').strip()
        self.lean = Path(prefix) / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
        self.version = subprocess.check_output([self.lean, '--version'], env=env, encoding='utf8').strip()
        require('version 4.22.0,' in self.version, self.version)
        self.out = Path(tempfile.mkdtemp(prefix='orbit-theorem-audit-', dir=self.math / '.lake'))
        require(not any(self.out.iterdir()), 'Object directory is not empty')
        libs = [self.math, *sorted(p for p in (self.math / '.lake/packages').iterdir() if p.is_dir())]
        self.paths = [self.out, *(p / '.lake/build/lib/lean' for p in libs)]
        env['LEAN_PATH'] = os.pathsep.join(map(str, self.paths))
        self.env = env
        self.records = {}

    def obj(self, name):
        return self.out / (name + '.olean')

    def compile(self, name, src, deps):
        obj = self.obj(name)
        file = HERE / (name + '.lean')
        require(file.read_bytes() == src, name + ': changed before compilation')
        inputs = {dep: self.records[dep]['objectSHA256'] for dep in deps}
        cmd = [self.lean, '-DwarningAsError=true', '--root=' + str(HERE), '-o', obj, file]
        result = subprocess.run(cmd, cwd=self.math, env=self.env, capture_output=True, encoding='utf8')
        require(result.returncode == 0 and obj.is_file(),
                f'{name}: Lean returned {result.returncode}\n{result.stdout}\n{result.stderr}')
        require(file.read_bytes() == src, name + ': changed during compilation')
        return dict(sourceSHA256=sha(src), objectSHA256=sha(obj.read_bytes()),
                    imports=dependencies(src), dependencyObjects=inputs,
                    exitCode=result.returncode, stdout=result.stdout, stderr=result.stderr)

    def build(self, roots, jobs, check, progress=print):
        sources, graph = closure(roots)
        todo = set(graph)
        rank = {name: 1 for name in graph}
        for name in reversed(graph):
            for dep in graph[name]:
                rank[dep] = max(rank[dep], rank[name] + 1)
        for name, deps in graph.items():
            if name not in self.records:
                continue
            row = self.records[name]
            if (row['sourceSHA256'] == sha(sources[name]) and not (set(deps) & todo)
                    and row['dependencyObjects'] == {d: self.records[d]['objectSHA256'] for d in deps}
                    and sha(self.obj(name).read_bytes()) == row['objectSHA256']):
                todo.remove(name)
            else:
                self.records.pop(name)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            active = {}
            while todo or active:
                ready = sorted((n for n in todo if set(graph[n]) <= self.records.keys()),
                               key=lambda n: (-rank[n], n))
                for name in ready[:jobs - len(active)]:
                    todo.remove(name)
                    active[pool.submit(self.compile, name, sources[name], graph[name])] = name
                require(active, f'Missing or circular dependencies: {sorted(todo)}')
                for job in wait(active, return_when=FIRST_COMPLETED).done:
                    name = active.pop(job)
                    row = job.result()
                    check(name, sources[name], row)
                    self.records[name] = row
                    progress(f'{len(graph)-len(todo)-len(active)}/{len(graph)} {name}')
        return sources, graph


def probe(build, name, src, expected):
    """Check an independent statement or append reports in a separate copy."""
    path = build.out / (name + '.lean')
    path.write_bytes(src)
    result = subprocess.run([build.lean, '-DwarningAsError=true',
                             '--root=' + str(build.out), path], cwd=build.math,
                            env=build.env, capture_output=True, encoding='utf8')
    require(result.returncode == 0, result.stdout + result.stderr)
    return dict(sourceSHA256=sha(src), exitCode=result.returncode,
                stdout=result.stdout, stderr=result.stderr,
                axioms=parse_reports(name, result.stdout, expected))


def finish(build, sources, graph):
    """Recheck every record, including any built before the final entry was ready."""
    require((sources, graph) == closure([ENTRY]), 'The import closure changed')
    require(build.paths[0] == build.out and build.env['LEAN_PATH'].split(os.pathsep) ==
            list(map(str, build.paths)), 'Unexpected Lean search path')
    rows, private_checks, seen = {}, {}, set()
    private_count = 0
    for name, deps in graph.items():
        row, src = build.records[name], sources[name]
        require(sha(src) == row['sourceSHA256'] and dependencies(src) == row['imports'],
                name + ': changed source or imports')
        require(row['dependencyObjects'] == {d: rows[d]['objectSHA256'] for d in deps},
                name + ': wrong dependency object')
        require(sha(build.obj(name).read_bytes()) == row['objectSHA256'],
                name + ': wrong output object')
        check_module(name, src, row)
        public, private = inspect_source(name, src)
        require(not seen.intersection(public) and len(public) == len(set(public)),
                name + ': duplicate public declaration')
        seen.update(public)
        if private:
            copy = 'AuditPrivate' + name
            tail = ''.join('\n#print axioms ' + n for n in private) + '\n'
            expected = public + ['_private.' + copy + '.0.' + n for n in private]
            private_checks[name] = probe(build, copy, src + tail.encode(), expected)
            private_checks[name]['appended'] = tail
            private_count += len(private)
        rows[name] = row
    require({TARGET, EXPLICIT} <= rows[ENTRY]['axioms'].keys(), 'Missing theorem endpoints')
    require({'OrbitSeq.finite_full', 'OrbitSeq.matrix_action', 'OrbitSeq.unique_ideal',
             'OrbitSeq.joint_generators', 'OrbitSeq.Tower.Path.limit',
             'OrbitClosed.Heads.classify_all'} <= seen, 'Missing bridge theorems')
    signature = '''import OrbitTheorem
set_option autoImplicit false
open OrbitSeq
theorem checkOrbitRealization
    (P : Type) [SemilatticeSup P] [OrderBot P] [Countable P] [Nontrivial P]
    (ε : ℝ) (he : 0 < ε) : ∃ K : ℝ, K < 1 + ε ∧ Realizes P K :=
  OrbitSeq.realization P ε he
#print axioms checkOrbitRealization
#check @OrbitSeq.explicit
'''
    endpoint = probe(build, 'AuditOrbitSignature', signature.encode(), ['checkOrbitRealization'])
    endpoint['source'] = signature
    clean(build.math)
    require((sources, graph) == closure([ENTRY]), 'Source changed during final checks')
    report = dict(
        command=['python', '-B', '-X', 'utf8', 'operator-powers/verify_orbit_theorem.py',
                 '<built-mathlib-checkout>'],
        leanCommand=['lean', '-DwarningAsError=true', '--root=<operator-powers>',
                     '-o', '<fresh-directory>/<module>.olean', '<operator-powers>/<module>.lean'],
        workingDirectory='pinned Mathlib checkout', version=build.version,
        mathlibRevision=REVISION, cleanMathlib=True, freshProjectObjects=True,
        searchPath=['<fresh-directory>', '<mathlib>/.lake/build/lib/lean',
                    '<mathlib>/.lake/packages/*/.lake/build/lib/lean'],
        entry=ENTRY, targets=[TARGET, EXPLICIT], unconditionalRealization=True,
        allowedAxioms=sorted(ALLOWED), moduleCount=len(rows), publicTheorems=len(seen),
        privateTheorems=private_count, privateChecks=private_checks, signatureCheck=endpoint,
        modules=rows, exitCode=0,
        scope='Common complex matrix on all finite lp (p >= 1) and c0. Every positive power: '
              'all orbit tails, closed invariant subspaces and closed forward-invariant sets.')
    with OUTPUT.open('w', encoding='utf8', newline='\n') as f:
        json.dump(report, f, ensure_ascii=False, indent=2)
        f.write('\n')
    print(f'Verified {len(rows)} modules, {len(seen)} public and {private_count} private theorems.')


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mathlib', type=Path, nargs='?', default=DEFAULT_MATH,
                        help='clean, built checkout of pinned Mathlib; lake must be on PATH')
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    require(args.jobs > 0, '--jobs must be positive')
    for name, src in closure([ENTRY])[0].items():
        inspect_source(name, src)
    build = Build(args.mathlib)
    src, graph = build.build([ENTRY], args.jobs, check_module,
                             lambda message: print(message, flush=True))
    finish(build, src, graph)


if __name__ == '__main__':
    run()
