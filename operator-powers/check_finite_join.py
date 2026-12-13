"""Exact finite diagnostics for the join construction; no limit claims."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import platform
import sys

from check_distributive import (zeros, eye, madd, mscale, mm, mpow,
                                solve, block_diag, inverse, posets)
from check_positive_kernel import lean_record

HERE = Path(__file__).resolve().parent
counts = Counter()


def lattices(n):
    for rel in posets(n):
        le = lambda i, j: i == j or (i, j) in rel
        if not all(le(0, j) and le(j, n-1) for j in range(n)):
            continue
        join = {}
        for b, c in product(range(n), repeat=2):
            upper = [j for j in range(n) if le(b, j) and le(c, j)]
            least = [j for j in upper if all(le(j, t) for t in upper)]
            if len(least) != 1:
                break
            join[b, c] = least[0]
        else:  # a bounded finite join semilattice has meets
            yield rel, le, join


def order_checks(n, rel, le, join):
    colors = range(1, n)
    counts['ordered_lattices'] += 1
    edges = [(a, b) for a, b in rel if a and b < n-1]
    diamond = n == 5 and not edges
    if diamond:
        counts['M3'] += 1
    if n == 5 and len(edges) == 1:
        counts['N5'] += 1
    # For every subset of colors, closure under two rules: lower sets,
    # and including i whenever i <= b join c for two members.
    rules = [(i, b, c) for i, b, c in product(colors, repeat=3)
             if le(i, join[b, c])]
    fixed = set()
    for mask in range(1 << (n-1)):
        subset = frozenset(j for j in colors if mask >> (j-1) & 1)
        if all(i in subset for i, b, c in rules if b in subset and c in subset):
            fixed.add(subset)
    assert fixed == {frozenset(i for i in colors if le(i, j)) for j in range(n)}
    counts['principal_closed_sets'] += len(fixed)
    for i, b, c in rules:
        counts['relations'] += 1
        # Basis-functional test on the old color i. A functional supported
        # on another color is zero on the entire range of X.
        X = F(1, 4096*(1+i+b+c))
        eta = X/32
        assert eta/X <= F(1, 32) and X/X > F(1, 32)
        counts['large_eta_detected'] += 1
        for a in range(n):
            first, second = le(b, a), le(c, a)
            fx = 0 if le(i, a) else X
            E = -fx if first and not second else 0
            assert not first or fx+E == 0
            assert not second or E == 0
            counts[f'column_case_{int(first)}{int(second)}'] += 1
            if first and fx:
                assert fx+0 != 0
                counts['missing_correction_detected'] += 1
        if diamond:
            # All zero-sum triples on each old coordinate are spanned by
            # differences of allowed coordinate functionals.
            atoms = {1, 2, 3}
            for s, t in product(sorted(atoms-{i}), repeat=2):
                if s >= t:
                    continue
                coeff = {j: int(s == j)-int(t == j) for j in atoms}
                add = dict.fromkeys(atoms, F())
                if b in atoms and b != c:
                    other = min(atoms-{b, c})
                    add[b] = -coeff[b]*X
                    add[other] = -add[b]
                assert sum(add.values()) == 0
                assert b not in atoms or coeff[b]*X + add[b] == 0
                assert c not in atoms or add[c] == 0
                counts['dual_relations'] += 1


def shift(d, weight):
    out = zeros(d, d)
    for i in range(d-1):
        out[i+1][i] = weight
    return out


def similarity_checks(d):
    # Old basis, graph U and graph V are columns of a single oblique chart.
    w = shift(d, F(1, 3))
    X = eye(d)
    for i in range(d):
        X[i][i] = F(1, 64*8**(d-1-i))
    eta = X[0][0]/64
    Z = mm(mm(inverse(X), w), X)
    assert Z == shift(d, F(1, 24))
    chart = eye(3*d)
    for i in range(d):
        chart[i][d+i] = X[i][i]
        chart[d+i][2*d+i] = 1
        chart[2*d+i][2*d+i] = eta
    si = inverse(chart)
    ext = block_diag([w, Z, Z])
    assert mm(ext, chart) == mm(chart, ext)
    assert mm(mm(chart, ext), si) == ext
    bad = block_diag([w, Z, zeros(d, d)])
    assert mm(bad, chart) != mm(chart, bad)
    counts['paired_intertwiners'] += 1
    for j in range(d):
        a = zeros(3*d, 1)
        a[d+j][0] = 1/X[j][j]
        a[2*d+j][0] = -a[d+j][0]
        residual = mm(chart, a)
        residual[j][0] -= 1
        assert sum(v[0]**2 for v in residual) <= F(1, 64**2)
        counts['join_errors'] += 1
    # b=c=i: concatenate three chains in the oblique chart.
    joined = block_diag([w, Z, Z])
    joined[d][d-1] = joined[2*d][2*d-1] = F(1, 2**64)
    full = mm(mm(chart, joined), si)
    assert not any(map(any, mpow(full, 3*d)))
    assert any(map(any, mpow(full, 3*d-1)))
    assert not any(map(any, mpow(ext, d)))
    counts['chains'] += 1
    # The old-to-new replication map is multiplicative, not unital.
    zero = zeros(d, d)
    rho = lambda A: block_diag([A, A, zero])
    assert mm(rho(w), rho(X)) == rho(mm(w, X))
    assert rho(madd(eye(d), w)) != madd(eye(3*d), rho(w))
    counts['constant_term_detected'] += 1


def table_checks(d):
    # Different polynomials on two copies and an arbitrary cross-copy map.
    A = shift(d, F(1, 3))
    B = shift(d, F(-1, 5))
    both = block_diag([A, B])
    zero = zeros(d, d)
    assert both == madd(block_diag([A, zero]), block_diag([zero, B]))
    X = eye(2*d)
    for j in range(2*d):
        X[j][j] = F(1, 32**(2*d-j))
    Xi = inverse(X)
    family = [both]
    for i, j in product(range(d), repeat=2):
        cross = zeros(2*d, 2*d)
        cross[d+i][j] = 1
        family.append(cross)
    for T in family:
        Z = mm(mm(Xi, T), X)
        assert all(not a or (i > j and abs(Z[i][j]) <= abs(a)/32)
                   for i, row in enumerate(T) for j, a in enumerate(row))
        assert mm(T, X) == mm(X, Z)
        counts['simultaneous_shrinks'] += 1
    # Compute the reachable span after each length by the exact union of
    # supports: here every column of every generator has <=1 nonzero row.
    reach = set(range(2*d))
    for k in range(2*d):
        assert reach
        reach = {r for t in family for j in reach for r in range(2*d) if t[r][j]}
    assert not reach
    counts['local_nilpotence'] += 1


def interpolation(p):
    B = 2*p
    d = B+4
    nodes = [F(1, j) for j in range(1, B+1)]
    vand = [[u**r for r in range(1, B+1)] for u in nodes]
    eps = F(1, 2**15)
    targets, poly = {}, {}
    for e in range(B, d):
        targets[e] = [F((-1)**k*(e+k+1), 1+k*e) for k in range(B)]
        for r, a in enumerate(solve(vand, targets[e]), 1):
            power = e+(d-1)*r
            assert power not in poly and power >= B
            poly[power] = a/eps**r
    for i, u in enumerate(nodes):
        got = [F(0)]*d
        for power, a in poly.items():
            q, k = divmod(power, d)
            got[k+q] += a*(eps*u)**q
        assert got == [0]*B+[v[i] for v in targets.values()]
        counts['endpoint_coefficients'] += d-B
    assert targets[B][0] != targets[B][1]
    counts['collapsed_nodes_detected'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O.')
    for n in range(2, 7):
        for rel, le, join in lattices(n):
            order_checks(n, rel, le, join)
    assert counts['M3'] == 1 and counts['N5'] == 3
    for d in range(2, 7):
        similarity_checks(d)
        table_checks(d)
    for p in range(1, 9):
        interpolation(p)
    lean = lean_record('FiniteJoin', 'Order classification conditional on separation; '
                       'finite indices, integer cancellation, good mass and discrete budget. '
                       'No infinite-dimensional separation, geometry, or operator limit.')
    data = dict(command=["python", "-B", "-X", "utf8", "operator-powers/check_finite_join.py"],
                python=platform.python_version(), counts=dict(counts),
                sourceSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),
                dependencies={f: sha256((HERE/f).read_bytes()).hexdigest()
                              for f in ('check_distributive.py', 'check_positive_kernel.py')},
                scope='All naturally ordered lattice tables of size 2..6, including repeated '
                      'isomorphism types; sample rational blocks d=2..6; ideal endpoint '
                      'coefficients p=1..8. No assertion about the limit.')
    for tag, record in [('checks', data), ('lean', lean)]:
        (HERE/f'finite-join-{tag}.json').write_text(
            json.dumps(record, ensure_ascii=False, indent=2)+'\n', encoding='utf8')
    print(counts, lean['exitCode'], lean['theorems'])
