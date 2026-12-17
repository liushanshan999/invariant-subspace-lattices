"""Recheck every base object and rebuild the classification in a fresh directory."""
import argparse
import json
import os
from pathlib import Path

import verify_orbit_theorem as proof


ROOTS = ['ThinLinear', 'ThinPrime']
EXPECTED = {'ThinChain', 'ThinCode', 'ThinSplit', 'ThinPositive', 'ThinNecessity',
            'ThinTheorem', 'ThinLinear', 'ThinPrime'}
OUTPUT = proof.HERE / 'thin-lean.json'
SIGNATURE = '''import ThinLinear
import ThinPrime
set_option autoImplicit false
open TopologicalSpace Set CompleteLattice
theorem exactClassification (L : Type) [CompleteLattice L] [Nontrivial L] [IsCompactlyGenerated L]
    (h : ¬ ∃ f : (ℕ → Bool) → L, ∀ i j, i ≠ j → ¬ f i ≤ f j) :
    (∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E)
       (_ : CompleteSpace E) (_ : SeparableSpace E)
       (T : E →L[ℂ] E) (F : L → Submodule ℂ E),
     (∀ a b, F a ≤ F b ↔ a ≤ b) ∧
     ∀ U : Submodule ℂ E,
       (IsClosed (U : Set E) ∧ MapsTo T (U : Set E) U) ↔ ∃ a, U = F a)
    ↔ Countable {x : L // IsCompactElement x} := (Thin.classification L h).1
theorem exactLower (P : Type) [PartialOrder P] [Nonempty P] :
    Thin.Attainable (LowerSet P) ↔ Countable P := (Thin.lower_classification P).1
theorem exactChain (L : Type) [CompleteLinearOrder L] [Nontrivial L] [Countable L] :
    ThinPositive.Universal L := (Thin.countable_chain L).2
#print axioms exactClassification
#print axioms exactLower
#print axioms exactChain
#print ThinPositive.Universal
#print Thin.Attainable
#print Thin.Wide
#check @Thin.dichotomy
'''


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mathlib', type=Path, nargs='?', default=proof.DEFAULT_MATH)
    args = parser.parse_args()
    sources, graph = proof.closure(ROOTS)
    base, deps = proof.closure([proof.ENTRY])
    proof.require(set(sources) - set(base) == EXPECTED, 'Changed extension module list')
    for name in EXPECTED:
        _, private = proof.inspect_source(name, sources[name])
        proof.require(not private, f'{name}: add explicit private declaration reports')
    raw = proof.OUTPUT.read_bytes()
    report = json.loads(raw)
    build = proof.Build(args.mathlib)
    rows = report['modules']
    proof.require(report['exitCode'] == 0 and report['version'] == build.version and
                  report['mathlibRevision'] == proof.REVISION and report['entry'] == proof.ENTRY
                  and rows.keys() == base.keys() and report['freshProjectObjects'],
                  'Run verify_orbit_theorem.py on this checkout first')
    for name, src in base.items():
        row = rows[name]
        proof.require(proof.sha(src) == row['sourceSHA256'] and
                      proof.dependencies(src) == row['imports'] and
                      row['dependencyObjects'] == {n: rows[n]['objectSHA256'] for n in deps[name]},
                      f'{name}: base source or dependency changed')
        proof.check_module(name, src, row)

    def matches(folder):
        return all((folder / (n + '.olean')).is_file() and
                   proof.sha((folder / (n + '.olean')).read_bytes()) == r['objectSHA256']
                   for n, r in rows.items())

    paths = (build.math / '.lake').glob('orbit-theorem-audit-*/OrbitTheorem.olean')
    objects = next((p.parent for p in paths if matches(p.parent)), None)
    proof.require(objects is not None, 'Need matching base objects: run verify_orbit_theorem.py')
    build.paths.insert(1, objects)
    build.env['LEAN_PATH'] = os.pathsep.join(map(str, build.paths))
    build.records = rows.copy()
    results = {}
    for name, local in graph.items():
        if name in rows:
            continue
        src = sources[name]
        row = build.compile(name, src, local)
        proof.check_module(name, src, row)
        build.records[name] = results[name] = row
        print(f'{name}: {len(row["checkedDeclarations"])} checked', flush=True)
    check = proof.probe(build, 'ThinAudit', SIGNATURE.encode('utf8'),
                        ['exactClassification', 'exactLower', 'exactChain'])
    check['source'] = SIGNATURE
    proof.clean(build.math)
    proof.require(raw == proof.OUTPUT.read_bytes() and (sources, graph) == proof.closure(ROOTS)
                  and matches(objects), 'Input changed during build')
    for n, row in results.items():
        proof.require(proof.sha(build.obj(n).read_bytes()) == row['objectSHA256'],
                      n + ': changed object')
    total = sum(len(r['checkedDeclarations']) for r in results.values())
    output = dict(command=['python', '-B', '-X', 'utf8', 'operator-powers/verify_thin.py'],
                  leanCommand=report['leanCommand'], version=build.version, mathlibRevision=proof.REVISION,
                  verifiedBaseObjects=len(base), baseReport='orbit-theorem-lean.json',
                  baseReportSHA256=proof.sha(raw), freshExtensionModules=len(results),
                  publicExtensionTheorems=total, allowedAxioms=sorted(proof.ALLOWED),
                  signatureCheck=check, modules=results, exitCode=0)
    OUTPUT.write_bytes((json.dumps(output, ensure_ascii=False, indent=2) + '\n').encode('utf8'))
    print(f'{len(base)} base objects matched; {len(results)} modules rebuilt; {total} theorems.')


if __name__ == '__main__':
    run()
