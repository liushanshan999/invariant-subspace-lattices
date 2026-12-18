"""Clean build of all project modules, with no search for previous project objects."""
from pathlib import Path
import argparse, datetime, json, os, sys, time

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / 'operator-powers'))
import verify_orbit_theorem as v
import verify_thin as t

def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def emit(name, data):
    (root / name).write_bytes((json.dumps(data, indent=2, ensure_ascii=False)+'\n').encode())

class Clean(v.Build):
    def compile(self, name, src, deps):
        v.require(not self.obj(name).exists(), f'{name}: pre-existing project object')
        started = stamp()
        row = super().compile(name, src, deps)
        row.update(started=started, finished=stamp())
        return row

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('mathlib', type=Path)
    ap.add_argument('--jobs', type=int, default=3)
    ap.add_argument('--bin', type=Path, help='directory containing lean and lake')
    args = ap.parse_args()
    if args.bin:
        os.environ['PATH'] = str(args.bin.resolve()) + os.pathsep + os.environ['PATH']
    start = stamp()
    roots = t.ROOTS + ['OrbitStatementCheck']
    sources, graph = v.closure(roots)
    base, deps = v.closure([v.ENTRY])
    v.require(len(base)==341 and len(sources)==350 and set(sources)-set(base)==t.EXPECTED|{'OrbitStatementCheck'}, 'Unexpected import graph')
    v.require({p.stem for p in v.HERE.glob('*.lean')} == set(sources), 'Extra or missing source')
    for name, src in sources.items():
        _, private = v.inspect_source(name,src)
        v.require(name in base or not private, 'Unexpected private theorem outside base')
    b = Clean(args.mathlib)
    v.require(not b.records and not any(b.out.iterdir()), 'Nonempty output directory')
    for dep in b.paths[1:]:
        v.require(not any((dep / (n+'.olean')).exists() for n in sources), 'Project module on dependency path')
    meta = dict(started=start, invocation=sys.orig_argv, cwd=str(Path.cwd()), lean=str(b.lean),
                mathlib=str(b.math), version=b.version, mathlibRevision=v.REVISION,
                projectObjectsInitially=0, objectDirectory=str(b.out), leanPath=list(map(str,b.paths)),
                note='Only the 350 project modules are rebuilt. Lean, Mathlib and its dependencies are prebuilt.')
    emit('run.json', meta)
    print(meta,flush=True)
    def progress(message):
        print(stamp(),message,flush=True)
        name=message.split()[-1]
        with (b.out/'checked.jsonl').open('a',encoding='utf8') as f:
            f.write(json.dumps([name,b.records[name]],ensure_ascii=False)+'\n')
    b.build(roots,args.jobs,v.check_module,progress)
    v.finish(b,base,deps)
    signature = v.probe(b,'ThinAudit',t.SIGNATURE.encode(),['exactClassification','exactLower','exactChain'])
    signature['source']=t.SIGNATURE
    v.require(b.records['OrbitStatementCheck']['checkedDeclarations']==['OrbitStatementCheck.all_sets'],'Missing direct statement')
    seen=set()
    for name, src in sources.items():
        row=b.records[name]
        v.check_module(name,src,row)
        v.require(row['sourceSHA256']==v.sha(src) and row['objectSHA256']==v.sha(b.obj(name).read_bytes()) and
                  row['dependencyObjects']=={d:b.records[d]['objectSHA256'] for d in graph[name]}, name)
        v.require(not seen.intersection(row['checkedDeclarations']),name)
        seen.update(row['checkedDeclarations'])
    v.require((sources,graph)==v.closure(roots) and len(b.records)==350,'Source change or missing object')
    v.require({'Thin.dichotomy','Thin.classification','Thin.lower_classification','Thin.countable_chain'}<=seen,'Missing classification endpoint')
    v.clean(b.math)
    ordinary = json.loads(v.OUTPUT.read_bytes())
    meta.update(finished=stamp(),exitCode=0, publicTheorems=len(seen),privateTheorems=ordinary['privateTheorems'],
                privateChecks=ordinary['privateChecks'],orbitProbe=ordinary['signatureCheck'],classificationProbe=signature,
                modules=b.records, moduleCount=len(b.records),allowedAxioms=sorted(v.ALLOWED),
                observedAxioms=sorted({a for r in b.records.values() for ax in r['axioms'].values() for a in ax}),
                leanCommand=ordinary['leanCommand'],baseReportSHA256=v.sha(v.OUTPUT.read_bytes()))
    emit('clean-build.json',meta)
    print('PASS',len(b.records),'modules;',len(seen),'public;',meta['privateTheorems'],'private.',flush=True)

if __name__=='__main__':
    main()
