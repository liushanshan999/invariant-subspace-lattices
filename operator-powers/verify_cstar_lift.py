"""Rebuild the complete import closure of the C*-algebra lifting and distance theorems."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from verify_join_limit import ALLOWED, REVISION, clean, require

HERE = Path(__file__).resolve().parent
TARGETS = ['CStarRamp.distance_nilpotents', 'CStarRamp.quasinilpotent_closure',
           'CStarRamp.ideal_path', 'CStarRamp.bridge', 'Recut.norm_lift',
           'Recut.recut_stage', 'Recut.advance_of_finite', 'Recut.quotient_of_finite',
           'Recut.stable', 'Recut.compress', 'Recut.test_works', 'Recut.ordinary',
           'Recut.quasinilpotent_lift', 'Recut.kernel_perturbation']


def run(math):
    math = math.resolve()
    binary = HERE.parent / '.tooling/lean-4.22.0-windows/bin'
    if binary.is_dir():
        os.environ['PATH'] = str(binary) + os.pathsep + os.environ['PATH']
    clean(math)
    prefix = subprocess.check_output(['lake', 'env', 'lean', '--print-prefix'],
                                     cwd=math, encoding='utf8').strip()
    lean = Path(prefix) / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    version = subprocess.check_output([str(lean), '--version'], encoding='utf8').strip()
    require('version 4.22.0,' in version, version)
    out = Path(tempfile.mkdtemp(prefix='cstar-lift-audit-', dir=math / '.lake'))
    libs = [math, *sorted(p for p in (math / '.lake/packages').iterdir() if p.is_dir())]
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(map(str, [out, *(p / '.lake/build/lib/lean' for p in libs)]))
    sources, deps, records = {}, {}, {}

    def discover(name):
        if name in sources:
            return
        require(re.fullmatch(r'CStar[A-Za-z]+', name), name)
        data = (HERE / (name + '.lean')).read_bytes()
        sources[name] = data
        deps[name] = [n for n in re.findall(r'^import (\S+)', data.decode('utf8'), re.M)
                      if not n.startswith('Mathlib.')]
        for n in deps[name]:
            discover(n)

    discover('CStarLift')
    lifting = sorted(sources)
    discover('CStarApprox')
    discover('CStarPerturbation')

    def compile_one(name):
        text = sources[name].decode('utf8').replace('\r\n', '\n')
        require(not re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|opaque|postulate|'
                              r'native_decide|extern|implemented_by|run_tac|run_cmd|ofReduceBool|'
                              r'ofReduceNat|elab|macro|initialize|addDecl|addAndCompile)\b', text), name)
        require(re.findall(r'^set_option .*$', text, re.M) == ['set_option autoImplicit false'], name)
        declared = re.findall(r'^[ \t]*(?:theorem|lemma) ([\w.]+)', text, re.M)
        printed = re.findall(r'^#print axioms ([\w.]+)$', text, re.M)
        require(declared and printed == declared, f'{name}: {declared} vs {printed}')
        obj = out / (name + '.olean')
        result = subprocess.run([str(lean), '-DwarningAsError=true', '--root=' + str(HERE),
                                 '-o', str(obj), str(HERE / (name + '.lean'))],
                                env=env, cwd=math, capture_output=True, encoding='utf8')
        require(result.returncode == 0 and obj.is_file(), result.stdout + result.stderr)
        rows = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]+)\]", result.stdout)
        require(len(rows) == len(declared) and all(
            n == d or n.endswith('.' + d) for (n, _), d in zip(rows, printed)), name)
        for theorem, axioms in rows:
            require(set(axioms.split(', ')) <= ALLOWED, theorem)
        print(name, len(rows), 'theorems checked', flush=True)
        return dict(command=['lean', '-DwarningAsError=true', '--root=operator-powers',
                             '-o', '<fresh>/' + obj.name, 'operator-powers/' + name + '.lean'],
                    imports=re.findall(r'^import (\S+)', text, re.M),
                    sourceSHA256=hashlib.sha256(sources[name]).hexdigest(),
                    exitCode=result.returncode, checkedDeclarations=[n for n, _ in rows],
                    stdout=result.stdout, stderr=result.stderr)

    running = {}
    todo = list(sources)
    with ThreadPoolExecutor(max_workers=2) as pool:
        while todo or running:
            for name in list(todo):
                if len(running) < 2 and all(d in records for d in deps[name]):
                    running[pool.submit(compile_one, name)] = name
                    todo.remove(name)
            require(running, 'Import cycle')
            for future in wait(running, return_when=FIRST_COMPLETED)[0]:
                records[running.pop(future)] = future.result()
    clean(math)
    for name, data in sources.items():
        require(data == (HERE / (name + '.lean')).read_bytes(), 'Source changed: ' + name)
    names = [n for row in records.values() for n in row['checkedDeclarations']]
    require(set(TARGETS) <= set(names) and len(set(names)) == len(names), 'Target or duplicate')
    require('@quasinilpotent_lift :' in records['CStarLift']['stdout'], 'Missing final type')
    require('@kernel_perturbation :' in records['CStarPerturbation']['stdout'], 'Missing kernel type')
    report = dict(command=['python', '-B', '-X', 'utf8', 'operator-powers/verify_cstar_lift.py',
                           '<mathlib>'], version=version, mathlibRevision=REVISION, exitCode=0,
                  cleanMathlib=True, freshProjectObjects=True, allowedAxioms=sorted(ALLOWED),
                  publicTheorems=len(names), targets=TARGETS, liftingImportClosure=lifting,
                  modules=dict(sorted(records.items())), unconditionalApproximation=True,
                  unconditionalIdealPath=True, unconditionalLifting=True,
                  scope='Distance, continuous paths, norm-preserving quasinilpotent lifts and '
                        'a fixed kernel correction with simultaneous approximation of its '
                        'representative and image. Exact simultaneous preservation of '
                        'higher power norms by a lift is not asserted.')
    (HERE / 'cstar-lifts-lean.json').write_bytes(
        (json.dumps(report, ensure_ascii=False, indent=2) + '\n').encode('utf8'))
    print(f'Checked {len(names)} declarations in {len(records)} modules; lift imports {len(lifting)}.')


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mathlib', type=Path, help='clean, built Mathlib checkout')
    run(cli.parse_args().mathlib)
