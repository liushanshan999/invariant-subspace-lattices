"""Rebuild the distance theorem (only) against a clean, built Mathlib checkout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from verify_join_limit import ALLOWED, REVISION, clean, require

HERE = Path(__file__).resolve().parent
MODULES = ('CStarRamp', 'CStarRow', 'CStarWeight', 'CStarCut', 'CStarUnit', 'CStarApprox')
TARGETS = ['CStarRamp.distance_nilpotents', 'CStarRamp.quasinilpotent_closure']


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mathlib', type=Path, help='clean, built Mathlib checkout')
    math = cli.parse_args().mathlib.resolve()
    clean(math)
    prefix = subprocess.check_output(['lake', 'env', 'lean', '--print-prefix'],
                                     cwd=math, encoding='utf8').strip()
    lean = Path(prefix) / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
    version = subprocess.check_output([str(lean), '--version'], encoding='utf8').strip()
    require('version 4.22.0,' in version, version)
    out = Path(tempfile.mkdtemp(prefix='approx-audit-', dir=math / '.lake'))
    libs = [math, *sorted(p for p in (math / '.lake/packages').iterdir() if p.is_dir())]
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(map(str, [out, *(p / '.lake/build/lib/lean' for p in libs)]))
    files = {name: HERE / (name + '.lean') for name in MODULES}
    sources = {name: path.read_bytes() for name, path in files.items()}
    records = {}
    for name, source in sources.items():
        text = source.decode('utf8').replace('\r\n', '\n')
        forbidden = re.findall(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by|native_decide|'
                               r'ofReduceBool|ofReduceNat|extern|run_tac|run_cmd|opaque|postulate|'
                               r'constant|assume|elab|macro|initialize|addDecl|addAndCompile)\b', text)
        require(not forbidden, f'{name}: review tokens {forbidden}')
        require(re.findall(r'^set_option .*$', text, re.M) == ['set_option autoImplicit false'], name)
        imports = re.findall(r'^import (.+)$', text, re.M)
        for imp in imports:
            require(imp.startswith('Mathlib.') or imp in records, f'{name} imports {imp}')
        declared = re.findall(r'^[ \t]*(?:theorem|lemma) ([\w.]+)', text, re.M)
        printed = re.findall(r'^#print axioms ([\w.]+)$', text, re.M)
        require(declared and printed == declared, f'{name}: missing axiom commands')
        obj = out / (name + '.olean')
        result = subprocess.run([str(lean), '-DwarningAsError=true', '--root=' + str(HERE),
                                 '-o', str(obj), str(files[name])],
                                env=env, cwd=math, capture_output=True, encoding='utf8')
        require(result.returncode == 0 and obj.is_file(), name + '\n' + result.stdout + result.stderr)
        rows = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]+)\]", result.stdout)
        names = [n for n, _ in rows]
        require(names == ['CStarRamp.' + n for n in printed], f'{name}: incomplete reports')
        for n, axioms in rows:
            require(set(axioms.split(', ')) <= ALLOWED, f'{n}: {axioms}')
        records[name] = dict(command=['lean', '-DwarningAsError=true', '--root=operator-powers',
                                     '-o', '<fresh>/' + obj.name, 'operator-powers/' + files[name].name],
                             imports=imports, sourceSHA256=hashlib.sha256(source).hexdigest(),
                             exitCode=result.returncode, checkedDeclarations=names,
                             stdout=result.stdout, stderr=result.stderr)
        print(f'{name}: {len(rows)} declarations checked', flush=True)
    clean(math)
    for name, path in files.items():
        require(sources[name] == path.read_bytes(), 'Source changed: ' + name)
    for target in TARGETS:
        require(target in records['CStarApprox']['checkedDeclarations'], 'Missing: ' + target)
    count = sum(len(m['checkedDeclarations']) for m in records.values())
    report = dict(command=['python', '-B', '-X', 'utf8', 'operator-powers/verify_cstar_approx.py',
                           '<mathlib>'], version=version, mathlibRevision=REVISION, exitCode=0,
                  cleanMathlib=True, freshProjectObjects=True, allowedAxioms=sorted(ALLOWED),
                  publicTheorems=count, targets=TARGETS, modules=records,
                  unconditionalApproximation=True,
                  scope='Distance and quasinilpotent approximation in any complex C*-algebra. '
                        'No lifting statement is part of this build.')
    (HERE / 'cstar-approx-lean.json').write_bytes(
        (json.dumps(report, ensure_ascii=False, indent=2) + '\n').encode('utf8'))
    print(f'Checked {count} declarations in {len(records)} modules.')


if __name__ == '__main__':
    main()
