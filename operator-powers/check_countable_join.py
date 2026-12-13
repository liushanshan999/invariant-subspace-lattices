"""Exact one-step diagnostics for countable-join.md, equations (1)-(4)."""
from collections import Counter
from fractions import Fraction as F
from functools import reduce
from hashlib import sha256
from itertools import combinations
import json
from math import isqrt
from operator import or_
from pathlib import Path
import platform
import sys

from check_distributive import block_diag, eye, inverse, madd, mm, mscale, zeros
from check_positive_kernel import lean_record

HERE = Path(__file__).resolve().parent
counts = Counter()


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def block_test(r, d):
    """Non-scalar X. The old color and all r new blocks have dimension d."""
    I, O = eye(d), zeros(d, d)
    W = zeros(d, d)
    X = zeros(d, d)
    for i in range(d):
        X[i][i] = F(1, 128 * 8**(d - 1 - i))
        if i:
            W[i][i-1] = F(1, 3)
    # An orthogonal change on the right makes X non-diagonal.
    rot = eye(d)
    rot[0][:2], rot[1][:2] = [F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]
    eta = X[0][0] / 128
    X = mm(X, rot)
    Z = mm(mm(inverse(X), W), X)
    assert sum(t*t for row in Z for t in row) == F(d-1, 24**2)
    # Chart acts on [old, input1, ..., inputr]; ambient rows are [old, E1, ..., Er].
    size = (r+1)*d
    chart = eye(size)
    for j in range(d):
        chart[j][d:2*d] = X[j]
        for s in range(1, r):
            chart[s*d+j][(s+1)*d+j] = -1
        chart[r*d+j][r*d+j] = eta
    # Recover columns from an arbitrary ambient vector, starting at Er.
    rec = eye(size)
    rec[r*d:] = mscale(1/eta, rec[r*d:])
    for s in range(r-1, 0, -1):
        rec[s*d:(s+1)*d] = madd(rec[s*d:(s+1)*d], rec[(s+1)*d:(s+2)*d])
    rec[:d] = madd(rec[:d], mscale(-1, mm(X, rec[d:2*d])))
    assert mm(rec, chart) == mm(chart, rec) == eye(size)
    counts['inverse_charts'] += 1
    assert mm(chart, O + I*r) == X + O*(r-1) + mscale(eta, I)
    counts['telescoping_basis_inputs'] += d
    lifted = block_diag([W] + [Z]*r)
    assert mm(lifted, chart) == mm(chart, lifted)
    counts['intertwined_columns'] += r
    # Replace the last Z by zero: U_r ceases to intertwine with Z.
    bad = block_diag([W] + [Z]*(r-1) + [O])
    assert mm(bad, chart) != mm(chart, lifted)
    counts['inconsistent_Z_detected'] += 1
    for selected in subsets(range(1, r+1)):
        # Check every old functional in a basis when the source is outside
        # the ideal; if every column is selected, it must vanish on that color.
        first = next((s for s in range(1, r+1) if s not in selected), None)
        g = I if first is not None else O
        fx = mm(g, X)
        lift = [g] + [mscale(-1, fx) if first is not None and s < first else O
                      for s in range(1, r+1)]
        corrected = [sum(row, []) for row in zip(*lift)]
        values = mm(corrected, chart)
        assert [row[:d] for row in values] == g
        for s in range(1, r+1):
            block = [row[s*d:(s+1)*d] for row in values]
            assert block == (fx if s == first else O)
            if s in selected:
                assert block == O
                counts['annihilated_column_blocks'] += 1
        counts['selection_patterns'] += 1
        if first is not None and first > 1:
            uncorrected = mm([row + [F(0)]*(r*d) for row in g], chart)
            assert [row[d:2*d] for row in uncorrected] != O
            counts['omitted_correction_detected'] += 1


def dot(u, v):
    if len(u) > len(v):
        u, v = v, u
    return sum((a*v[i] for i, a in u.items() if i in v), F())


def compressed_projection(vectors, p):
    """Rational Gram-Schmidt; return just the old p x p corner of P_span."""
    basis = []
    result = zeros(p, p)
    for vec in vectors:
        vec = vec.copy()
        for b, sq in basis:
            coeff = dot(vec, b) / sq
            if coeff:
                for j, x in b.items():
                    t = vec.get(j, F()) - x*coeff
                    if t:
                        vec[j] = t
                    else:
                        vec.pop(j, None)
        sq = dot(vec, vec)
        assert sq > 0, 'dependent columns'
        basis.append((vec, sq))
        old = [(j, x) for j, x in vec.items() if j < p]
        for i, x in old:
            for j, y in old:
                result[i][j] += x*y/sq
    return result


def trace(A):
    return sum(row[i] for i, row in enumerate(A))


def norm_bound(A):
    # A rational integer upper bound for ||A||_F ||A^{-1}||_F.
    sq = lambda B: sum(x*x for row in B for x in row)
    bound = sq(A)*sq(inverse(A))
    n = isqrt(int(bound)) + 1
    assert n*n >= bound
    return n


def model(name, old, colors, join, isolated_top=False, control=None):
    # Use X equal to a scalar times the slotwise isometry. Rotate the two
    # endpoints to their symmetric and antisymmetric coordinates simultaneously
    # on K' and every E. Every slot is then an independent identical copy;
    # J embeds in the symmetric copy only. Padding is perpendicular to J.
    p = len(old)
    m = 2*p
    tol = F(1, 2**m)
    A = eye(p)
    hub = int(isolated_top)
    for j in range(hub+1, p):
        A[hub][j], A[j][j] = F(3, 5), F(4, 5)
    old_cols = {i: {k: row[j] for k, row in enumerate(A) if row[j]}
                for j, i in enumerate(old)}
    assert all(dot(u, u) == 1 for u in old_cols.values())
    assert any(dot(u, v) for u, v in combinations(old_cols.values(), 2))
    L = norm_bound(A)
    inside = lambda i, B: join((i, join(B))) == join(B)
    full = [(i, C) for C in subsets(colors) if C for i in old if inside(i, C)]
    # Hold X, eta, and all pre-existing columns fixed between controls.
    scale = tol / (isqrt(sum(len(C) for i, C in full))+1)
    relations = [(i, C) for i, C in full if control is None or len(C) <= 2
                 or (control == 'one_extra' and (i, C) == (7, (1, 2, 4)))]
    width = sum(len(C) for i, C in relations)
    eta = scale*tol / (p*L)
    assert width*scale**2 <= tol**2 and eta/scale <= tol/(p*L)
    # Build all ambient columns, assigning a disjoint coordinate interval
    # to each relation. Process sparse middle/last columns first for speed.
    first, others = [], []
    offset = p
    for i, C in relations:
        for j, color in enumerate(C):
            if j == 0:
                u = {k: v*scale for k, v in old_cols[i].items()}
            else:
                u = {offset+j-1: F(-1)}
            u[offset+j] = eta if j == len(C)-1 else F(1)
            (first if j == 0 else others).append((color, u))
        offset += len(C)
    assert offset == p+width
    cols = others + list(old_cols.items()) + first
    max_sq = [F(), F()]
    top_sq = None
    for B in subsets(colors):
        if control is not None and B != (1, 2, 4):
            continue
        P = compressed_projection([u for i, u in old_cols.items() if inside(i, B)], p)
        R = compressed_projection([u for i, u in cols if i in B], p)
        # R = J* P_A J, P = P_M. Exact squared Frobenius norms of
        # (1-P_A) J P and (1-P) J* P_A, respectively. The first also
        # bounds the norm of its adjoint P J* (1-P_A).
        comp = madd(eye(p), mscale(-1, P))
        forward = trace(mm(mm(P, madd(eye(p), mscale(-1, R))), P))
        reverse = trace(mm(mm(comp, R), comp))
        if isolated_top and B == (1, 2, 4):
            assert inside(7, B) and old[0] == 7 and P == eye(p)
            top_sq = 1 - R[0][0]
            if control == 'pairs':
                assert top_sq == 1 and forward >= 1 > tol**2
                counts['pairwise_window_failure'] += 1
                continue
            assert 0 < top_sq <= tol**2
            if control == 'one_extra':
                counts['one_triple_recovery'] += 1
                continue
        assert 0 <= forward <= tol**2 and 0 <= reverse <= tol**2
        max_sq = [max(a, b) for a, b in zip(max_sq, (forward, reverse))]
        counts['tested_color_subsets'] += 1
        counts['frobenius_certificates'] += 2
    if control is None:
        counts['oblique_windows'] += 1
        counts['window_relations'] += len(relations)
    report = dict(model=name, old=old, colors=colors, m=m, relations=len(relations),
                  slotDimension=offset, squaredTolerance=str(tol**2),
                  Xscale=str(scale), eta=str(eta), lambdaUpperBound=L)
    if control is None:
        report.update(subsets=2**len(colors), maxForwardSquared=str(max_sq[0]),
                      maxReverseSquared=str(max_sq[1]))
    if top_sq is not None:
        report['topSquaredDistanceForThreeAtoms'] = str(top_sq)
    return report


def main():
    if not __debug__:
        raise RuntimeError('Run without -O.')
    for r in range(1, 7):
        for d in range(2, 6):
            block_test(r, d)
    boolean = lambda B: reduce(or_, B, 0)
    diamond = lambda B: {0: 0, 1: 1, 2: 2, 4: 4}.get(boolean(B), 7)
    pentagon = lambda B: {5: 7}.get(boolean(B), boolean(B))
    windows = [
        model('M3', (1, 2, 4), (1, 2, 4, 7), diamond),
        model('N5', (1, 3, 4), (1, 3, 4, 7), pentagon),
        model('Boolean B3, three pair joins outside window', (7, 1, 2),
              (7, 1, 2, 4), boolean, isolated_top=True),
    ]
    control = model('Boolean B3, only unary and binary relations', (7, 1, 2),
                    (7, 1, 2, 4), boolean, isolated_top=True, control='pairs')
    recovery = model('Boolean B3, add only (7, {1,2,4}) to unary and binary relations',
                     (7, 1, 2), (7, 1, 2, 4), boolean, isolated_top=True, control='one_extra')
    assert recovery['relations'] == control['relations'] + 1
    assert all(control[k] == recovery[k] == windows[-1][k] for k in ('Xscale', 'eta'))
    assert counts['selection_patterns'] == 4*sum(2**r for r in range(1, 7))
    report = dict(
        command=["python", "-B", "-X", "utf8", "operator-powers/check_countable_join.py"],
        python=platform.python_version(), counts=dict(counts),
        sourceSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),
        dependencies={name: sha256((HERE/name).read_bytes()).hexdigest()
                      for name in ('check_distributive.py', 'check_positive_kernel.py')},
        windows=windows, negativeControl=control, oneTripleRecovery=recovery,
        scope='Exact rational diagnostics only. Non-scalar X in the local tests '
              '(r=1..6, d=2..5); scalar slotwise X in three nonorthogonal windows '
              '(one-dimensional old colors). The two squared Frobenius estimates '
              'imply (3) and both inequalities of (4) for every vector in each '
              'tested window. No assertion about a full tower, infinite-dimensional '
              'limits, or the classification of invariant subspaces.')
    lean = lean_record('CountableJoin',
                       'Discrete first-missing cut, recovery, telescope, matching and '
                       'finite witness implications. No Hilbert space estimates, '
                       'tower limit or invariant-subspace classification.')
    for kind, data in [('checks', report), ('lean', lean)]:
        (HERE/f'countable-join-{kind}.json').write_text(
            json.dumps(data, indent=2, ensure_ascii=False)+'\n', encoding='utf8')
    print(dict(counts))
    print('B3 squared distances (pairs, add one triple, full):',
          [t['topSquaredDistanceForThreeAtoms'] for t in (control, recovery, windows[-1])])


if __name__ == '__main__':
    main()
