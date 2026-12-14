"""Check the direct set-theoretic formulation against an audited OrbitTheorem build."""
import argparse
import json
import os
from pathlib import Path

import verify_orbit_theorem as proof

NAME = 'OrbitStatementCheck'
OUTPUT = proof.HERE / 'orbit-statement-lean.json'


def run():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('mathlib', type=Path, nargs='?', default=proof.DEFAULT_MATH)
    build = proof.Build(args.parse_args().mathlib)
    raw = proof.OUTPUT.read_bytes()
    report = json.loads(raw)
    proof.require(report['exitCode'] == 0 and report['version'] == build.version and
                  report['mathlibRevision'] == proof.REVISION and report['entry'] == proof.ENTRY,
                  'Rebuild OrbitTheorem with verify_orbit_theorem.py first')
    sources, graph = proof.closure([proof.ENTRY])
    rows = report['modules']
    proof.require(rows.keys() == sources.keys(), 'Different import closure')
    for name, src in sources.items():
        row = rows[name]
        proof.require(proof.sha(src) == row['sourceSHA256'] and
                      row['dependencyObjects'] == {n: rows[n]['objectSHA256'] for n in graph[name]},
                      f'{name}: source or dependencies changed')
        proof.check_module(name, src, row)

    # Only accept a directory whose entire project closure matches the local report.
    def matches(folder):
        return all((folder / (name + '.olean')).is_file() and
                   proof.sha((folder / (name + '.olean')).read_bytes()) == row['objectSHA256']
                   for name, row in rows.items())

    candidates = (build.math / '.lake').glob('orbit-theorem-audit-*/OrbitTheorem.olean')
    objects = next((p.parent for p in candidates if matches(p.parent)), None)
    proof.require(objects is not None, 'Run verify_orbit_theorem.py locally before this check')
    build.paths.insert(1, objects)
    build.env['LEAN_PATH'] = os.pathsep.join(map(str, build.paths))
    build.records = rows
    src = (proof.HERE / (NAME + '.lean')).read_bytes()
    proof.require(proof.dependencies(src) == [proof.ENTRY], 'Unexpected import')
    row = build.compile(NAME, src, [proof.ENTRY])
    proof.check_module(NAME, src, row)
    proof.require(row['checkedDeclarations'] == ['OrbitStatementCheck.all_sets'], 'Wrong statement')
    proof.clean(build.math)
    proof.require(raw == proof.OUTPUT.read_bytes(), 'Base report changed')
    result = dict(command=['python', '-B', '-X', 'utf8', 'operator-powers/verify_orbit_statement.py',
                           '<built-mathlib-checkout>'], version=build.version,
                  mathlibRevision=proof.REVISION, baseReportSHA256=proof.sha(raw),
                  verifiedBaseObjects=len(rows), module=NAME, **row)
    OUTPUT.write_bytes((json.dumps(result, ensure_ascii=False, indent=2) + '\n').encode('utf8'))
    print(row['stdout'].strip())


if __name__ == '__main__':
    run()
