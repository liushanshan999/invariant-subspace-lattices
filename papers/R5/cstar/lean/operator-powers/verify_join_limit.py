"""Audit the reduction alone, or rebuild the finite lattice theorem and all its local imports."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
REVISION = '79e94a093aff4a60fb1b1f92d9681e407124c2ca'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
BASE = {
    'JoinLimit': {'diamond_from_stages', 'from_stages', 'Stages.exists_limit', 'Layers.detects',
                  'Tower.propagate', 'Tower.exclude', 'Chain.reach', 'local_threshold',
                  'recipe_suffices', 'diamond_recipe', 'infinite_gap', 'local_reduction'},
    'JoinInterpolation': {'eight', 'interpolate', 'weight_bound', 'remove_pole', 'lift_eq',
                          'ideal_slot', 'zero_slot', 'lift_error'},
}
KEYS = {
    **BASE,
    'JoinSlots': {'corner', 'norm_x', 'norm_y_sub', 'y_last', 'y_first'},
    'JoinExtension': {'Rect.independent', 'Rect.cycle', 'Rect.line', 'Rect.close', 'Rect.long'},
    'JoinMultipliers': {'correct', 'cancel_below', 'exists_multipliers'},
    'JoinHomogeneous': {'nilpotent'},
    'JoinOldBound': {'orbit_independent', 'uniform'},
    'JoinPrice': {'evaluate', 'price_bound', 'degree_lower'},
    'JoinCycle': {'y_nil', 'reach_last', 'exists_block', 'simultaneous'},
    'JoinSlotLift': {'multi', 'ideal'},
    'JoinGlue': {'glue_dist', 'glue_poly', 'glue_X'},
    'JoinEnds': {'delta_ball', 'delta_sum'},
    'JoinNormalize': {'normalize'},
    'JoinSmallCopy': {'weighted', 'small_copy'},
    'JoinColourLift': {'node_facts', 'common'},
    'JoinLayer': {'Layer.family_bound', 'Layer.glue_ends'},
    'JoinStep': {'Layer.extend'},
    'JoinRepeat': {'Layer.polynomial', 'Layer.nilpotent', 'Layer.Lifted.reuse'},
    'JoinInitial': {'start_nil', 'start_long', 'whole_bound', 'initial', 'diamond'},
    'JoinDiamondStep': {'sizes', 'first_step'},
    'JoinSlotFrame': {'embed_norm', 'left_embed', 'right_embed', 'energy', 'pairing'},
    'JoinDetect': {'expand', 'isolate', 'reach'},
    'JoinPairTest': {'last_pair', 'missing', 'positive'},
    'JoinWindow': {'compact', 'hit', 'threshold', 'reserve', 'scheduled'},
    'JoinStable': {'transport', 'drift', 'stable', 'reuse'},
    'JoinSplice': {'spare', 'lengthen', 'splice'},
    'JoinObserve': {'checks', 'pull', 'transfer'},
    'JoinGraph': {'recover_build', 'build_recover', 'approximate', 'commute', 'block_close'},
    'JoinRechain': {'Decomp.on_colour', 'Decomp.bound', 'Decomp.perturb', 'Decomp.rechain'},
    'JoinZero': {'extend_mul', 'norm_block', 'perturbation', 'nil'},
    'JoinGraphCut': {'apply_D', 'fixed', 'back', 'bound'},
    'JoinGrouping': {'dim', 'stable', 'range_inc', 'old_mem', 'u_mem', 'v_mem'},
    'JoinCopies': {'make', 'covered', 'pair', 'block_nil'},
    'JoinGeometry': {'corrected', 'columns', 'chain'},
    'JoinSlotBack': {'bound', 'fixed', 'grow', 'back_colour', 'back_cut'},
    'JoinBudget': {'tol_pos', 'tol_anti', 'tol_zero', 'w_pos', 'w_cap', 'beta_pos', 'step', 'shrink'},
    'JoinEmbed': {'realize'},
    'JoinGlobal': {'ext_of_late', 'extend'},
    'JoinRead': {'fixed', 'bound', 'send_act', 'send_bound'},
    'JoinNode': {'replicate_mul', 'replicate_act'},
    'JoinPad': {'extend'},
    'JoinLink': {'iterate'},
    'JoinEven': {'preserve', 'pair', 'choose'},
    'JoinAdvance': {'advance', 'path'},
    'JoinSpatialAux': {'image', 'bottom', 'direct', 'size', 'columns'},
    'JoinSpatial': {'retract', 'realize'},
    'JoinFrame': {'realize'},
    'JoinStages': {'realize'},
    'JoinRealize': {'assemble'},
    'JoinTheorem': {'data', 'diamond', 'finite_lattice', 'explicit', 'five', 'necessary', 'exact_scope'},
}
SCOPES = {
    'JoinLimit': ('Conditional reduction for complex l2, including geometric separation, '
                  'convergence, spectral radius, and classification. This module alone is conditional.'),
    'JoinInterpolation': ('Scalar weights, the eight endpoints, ideal slots, and the '
                          'operator lifting estimate for one exponent.'),
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def clean(mathlib):
    rev = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=mathlib, text=True).strip()
    require(rev == REVISION, f'Mathlib revision mismatch: {rev}')
    edits = subprocess.check_output(['git', 'status', '--porcelain'], cwd=mathlib, text=True)
    require(not edits, 'Local edits in pinned Mathlib')


def inspect_source(name, data):
    text = data.decode('utf8').replace('\r\n', '\n')
    # Include all declarations, even if disconnected from the final theorem.
    forbidden = re.findall(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|implemented_by|native_decide|'
                           r'ofReduceBool|ofReduceNat|extern|run_tac|run_cmd|opaque|postulate|'
                           r'constant|assume|elab|macro|initialize|addDecl|addAndCompile)\b', text)
    require(not forbidden, f'{name}: review source tokens: {forbidden}')
    require(re.findall(r'^set_option .*$', text, re.M) == ['set_option autoImplicit false'],
            'Unexpected elaborator options')
    statements = re.findall(r'^[ \t]*(?:theorem|lemma) ([\w.]+)', text, re.M)
    audit = re.findall(r'^#print axioms ([\w.]+)$', text, re.M)
    names = sorted(v.split('.')[-1] for v in statements)
    require(len(set(audit)) == len(audit) and names == sorted(v.split('.')[-1] for v in audit),
            f'{name}: incomplete axiom audit')
    require(KEYS[name] <= set(audit), f'{name}: missing key theorem')
    imports = re.findall(r'^import (.+)$', text, re.M)
    deps = [i for i in imports if not i.startswith('Mathlib.')]
    namespace = re.search(r'^namespace (\w+)$', text, re.M).group(1)
    return namespace, audit, deps


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--interpolation', action='store_true')
    modes.add_argument('--cycle', action='store_true', help='rebuild and audit all dependencies')
    parser.add_argument('mathlib', type=Path, nargs='?', help='built Mathlib checkout with lake on PATH')
    args = parser.parse_args()
    names = list(KEYS) if args.cycle else ['JoinInterpolation' if args.interpolation else 'JoinLimit']
    if args.cycle:
        require(set(names) == {p.stem for p in HERE.glob('Join*.lean')},
                'Local module list differs from the Join*.lean source files')
    if args.mathlib:
        cwd = args.mathlib.resolve()
        lean = subprocess.check_output(['lake', 'env', 'lean', '--print-prefix'],
                                       cwd=cwd, encoding='utf8').strip()
        lean = Path(lean) / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
        env = os.environ.copy()
        source_root = str(HERE)
    else:
        sys.path.insert(0, str(ROOT / '.tooling/as-formal'))
        import run as local
        cwd = local.root / 'mathlib'
        lean = local.bin_dir / 'lean.exe'
        env = local.env.copy()
        source_root = '../../../operator-powers'
    clean(cwd)
    version = subprocess.check_output([str(lean), '--version'], cwd=cwd, env=env, encoding='utf8').strip()
    require('version 4.22.0,' in version, version)
    files = {name: HERE / f'{name}.lean' for name in names}
    data = {name: path.read_bytes() for name, path in files.items()}
    spec = {name: inspect_source(name, data[name]) for name in names}
    # The only local imports visible to Lean come from this newly allocated directory.
    out = Path(tempfile.mkdtemp(prefix='join-audit-', dir=cwd / '.lake'))
    libs = [cwd, *sorted(p for p in (cwd / '.lake/packages').iterdir() if p.is_dir())]
    search = [out, *(p / '.lake/build/lib/lean' for p in libs)]
    env['LEAN_PATH'] = os.pathsep.join(map(str, search))
    records = {}

    def compile_one(name):
        namespace, audit, deps = spec[name]
        obj = out / f'{name}.olean'
        cmd = [str(lean), '-DwarningAsError=true', '--root=' + source_root,
               '-o', str(obj), f'{source_root}/{name}.lean']
        result = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, encoding='utf8')
        require(result.returncode == 0 and obj.is_file(),
                f'{name}: Lean returned {result.returncode}\n{result.stdout}\n{result.stderr}')
        require('sorryAx' not in result.stdout + result.stderr, f'{name}: placeholder dependency')
        reports = re.findall(r"'" + namespace + r"\.([\w.]+)' depends on axioms: \[([^\]]*)\]",
                             result.stdout)
        require([n for n, _ in reports] == audit, f'{name}: missing or reordered reports')
        for decl, axioms in reports:
            require(set(axioms.split(', ')) <= ALLOWED, f'{name}.{decl}: {axioms}')
        print(f'{name}: {len(reports)} public theorems verified', flush=True)
        return dict(command=cmd, workingDirectory='pinned Mathlib checkout', version=version,
                    mathlibRevision=REVISION, sourceSHA256=hashlib.sha256(data[name]).hexdigest(),
                    imports=deps, namespace=namespace, exitCode=result.returncode,
                    checkedDeclarations=audit, allowedAxioms=sorted(ALLOWED),
                    stdout=result.stdout, stderr=result.stderr, unconditionalRealization=name == 'JoinTheorem')

    with ThreadPoolExecutor(max_workers=3) as pool:
        todo, active = list(names), {}
        while todo or active:
            for name in todo.copy():
                if len(active) >= 3:
                    break
                if set(spec[name][2]) <= records.keys():
                    todo.remove(name)
                    active[pool.submit(compile_one, name)] = name
            require(active, f'Missing or circular dependencies: {todo}')
            for job in wait(active, return_when=FIRST_COMPLETED).done:
                name = active.pop(job)
                records[name] = job.result()
    clean(cwd)
    for name in names:
        require(data[name] == files[name].read_bytes(), f'{name}: source changed during check')

    def save(filename, record):
        (HERE / filename).write_text(json.dumps(record, ensure_ascii=False, indent=2) + '\n',
                                     encoding='utf8')

    for name, filename in [('JoinLimit', 'join-limit-lean.json'),
                           ('JoinInterpolation', 'join-interpolation-lean.json')]:
        if name in records:
            records[name]['scope'] = SCOPES[name]
            save(filename, records[name])
    if args.cycle:
        total = sum(len(r['checkedDeclarations']) for r in records.values())
        save('join-cycle-lean.json', dict(
            command=['python', '-B', '-X', 'utf8', 'operator-powers/verify_join_limit.py', *sys.argv[1:]],
            version=version, mathlibRevision=REVISION, cleanMathlib=True,
            freshProjectObjects=True, leanPath=list(map(str, search)), exitCode=0,
            allowedAxioms=sorted(ALLOWED), publicTheorems=total,
            modules={n: records[n] for n in names}, unconditionalRealization=True,
            targets=['JoinTheorem.diamond', 'JoinTheorem.five', 'JoinTheorem.finite_lattice',
                     'JoinTheorem.explicit', 'JoinTheorem.exact_scope'],
            scope='End-to-end realization of the diamond and every nontrivial finite lattice '
                  'as the full closed invariant-subspace lattice of one quasinilpotent strict '
                  'contraction on complex l2, with infinite-dimensional strict quotients.'))
        print(f'All {len(names)} modules passed, {total} public theorems including dependencies.')


if __name__ == '__main__':
    run()
