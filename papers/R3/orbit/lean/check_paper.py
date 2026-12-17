"""Check the reader's joint statement against the just-rebuilt project."""
from pathlib import Path
import json, os, sys, subprocess, datetime

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root / 'operator-powers'))
import verify_orbit_theorem as v
import verify_thin as t

EXPECTED = ['paperStatement','paperReindex','paperChain','paperLower']

def main():
    raw = (root/'clean-build.json').read_bytes()
    build = json.loads(raw)
    run = json.loads((root/'run.json').read_bytes())
    v.require(all(build[k] == val for k, val in run.items()), 'Build and run differ')
    v.require(build['exitCode'] == 0 and build['moduleCount'] == 350 and
              build['projectObjectsInitially'] == 0 and build['mathlibRevision'] == v.REVISION,
              'Expected a completed fresh build')
    mathlib = Path(build['mathlib'])
    v.clean(mathlib)
    paths = list(map(Path,build['leanPath']))
    v.require(paths[0] == Path(build['objectDirectory']), 'Unexpected object directory')
    src, deps = v.closure(t.ROOTS + ['OrbitStatementCheck'])
    rows = build['modules']
    v.require(rows.keys() == src.keys(), 'Module graph changed')
    for key, data in src.items():
        row = rows[key]
        v.require(v.sha(data) == row['sourceSHA256'] and
                  v.sha((paths[0]/(key+'.olean')).read_bytes()) == row['objectSHA256'] and
                  {d:rows[d]['objectSHA256'] for d in deps[key]} == row['dependencyObjects'],key)
    env = os.environ.copy()
    env.pop('LEAN_SRC_PATH', None)
    env['LEAN_PATH'] = os.pathsep.join(map(str, paths))
    file = root/'probes/PaperStatement.lean'
    before = file.read_bytes()
    v.require(v.inspect_source('PaperStatement',before) == (EXPECTED, []),
              'Unexpected check declaration')
    command = [build['lean'], '-DwarningAsError=true', '--root='+str(file.parent), str(file)]
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    proc = subprocess.run(command,env=env,cwd=mathlib,capture_output=True,encoding='utf8')
    print(proc.stdout,proc.stderr,flush=True)
    v.require(proc.returncode == 0 and not proc.stderr and before == file.read_bytes(),'Joint check failed')
    axioms = v.parse_reports('PaperStatement',proc.stdout,EXPECTED)
    report = dict(cleanBuildSHA256=v.sha(raw),sourceSHA256=v.sha(before),exitCode=proc.returncode,
                  started=started,finished=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  command=command,stdout=proc.stdout,stderr=proc.stderr,axioms=axioms,
                  source=before.decode(),checkedObjects=len(rows))
    (root/'paper-check.json').write_bytes((json.dumps(report,ensure_ascii=False,indent=2)+'\n').encode())

if __name__ == '__main__':
    main()
