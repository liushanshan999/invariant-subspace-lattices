"""Rational finite diagnostics for interpolation-join.md, with nonuniform mass."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import platform
import sys

from check_positive_kernel import lean_record

HERE = Path(__file__).resolve().parent
counts = Counter()


def dot(x, y, mass):
    return sum(a*b*c for a, b, c in zip(x, y, mass, strict=True))


def apply(matrix, x):
    return [sum(a*b for a, b in zip(row, x, strict=True)) for row in matrix]


def dnorm(matrix, src, dst):
    return max(max(sum(map(abs, row)) for row in matrix),
               max(sum(abs(row[j])*a for row, a in zip(matrix, dst, strict=True))/b
                   for j, b in enumerate(src)))


def on_atoms(x, multiplicity):
    return sorted([abs(a) for a, n in zip(x, multiplicity, strict=True) for _ in range(n)],
                  reverse=True)


def rearrangement():
    for mass in [(1, 2, 4), (2, 1, 5), (3, 7, 2)]:
        for a, b in product((-2, -1, 0, 2), repeat=2):
            raw = [[a, b, 1], [1, -a, a+b], [b-a, 1, -b]]
            norm = dnorm(raw, list(map(F, mass)), list(map(F, mass)))
            U = [[F(c)/norm for c in row] for row in raw]
            V = [[U[j][i]*mass[j]/mass[i] for j in range(3)] for i in range(3)]
            assert dnorm(V, mass, mass) == 1
            for x in product((-3, 0, 2), repeat=3):
                tx = apply(U, x)
                left, right = on_atoms(tx, mass), on_atoms(x, mass)
                s = F()
                for u, v in zip(left, right, strict=True):
                    s += v-u
                    assert s >= 0
                    counts["partial_integrals"] += 1
                for w in [(3, -7, 2), (-2, 5, 0), (0, -1, -9)]:
                    assert dot(tx, w, mass) == dot(x, apply(V, w), mass)
                    bad = dot(x, apply(list(zip(*U)), w), mass)
                    counts["unweighted_transpose_fails"] += int(bad != dot(tx, w, mass))
                    weights = on_atoms(w, mass)
                    total = sum(abs(u*v)*t for u, v, t in zip(tx, w, mass))
                    for h in (0, 1, 4, 6):
                        tail = sum(u*max(0, v-h) for u, v in zip(right, weights))
                        assert total <= h*sum(left)+tail
                        counts["tail_bounds"] += 1
                    counts["weighted_transposes"] += 1


def corrections():
    # Two old slots of weight a/2, r new scalar coordinates of weight b.
    # X maps z to (p*z,q*z). The identity on a full selection is required
    # only modulo the old ideal: its image is then allowed to be nonzero.
    for r in range(1, 8):
        for a, b in [(F(1, 3), F(1, 37)), (F(2, 5), F(1, 2003))]:
            for p, q in [(F(2, 7), F(-1, 5)), (F(1, 11), F(3, 8))]:
                mass = [a/2, a/2] + [b]*r
                Xnorm = dnorm([[p], [q]], [b], mass[:2])
                for keep in product((False, True), repeat=r):
                    cut = next((j for j in range(r) if not keep[j]), 0)
                    correction = [0, 0] + [-(p+q)/2 if j < cut else 0 for j in range(r)]
                    assert dnorm([correction], mass, [a]) <= r*Xnorm
                    L = [F(1, 2), F(1, 2)] + correction[2:]
                    assert apply([L], [1, 1]+[0]*r) == [1]
                    for j in range(r):
                        col = [F()]*(r+2)
                        if j == 0:
                            col[:2] = [p, q]
                        else:
                            col[1+j] = -1
                        col[2+j] = F(1, 23) if j == r-1 else F(1)
                        got = apply([L], col)[0]
                        assert got == ((p+q)/2 if j == cut else 0)
                        if not all(keep) and keep[j]:
                            assert got == 0
                            counts["ordinary_retraction_fails"] += int(sum(col[:2]) != 0)
                        counts["column_images"] += 1
                    counts["selection_patterns"] += 1


def merge():
    mass = [F(1, 9), F(2, 13)]
    for depth in range(1, 6):
        paths = list(product((0, 1, 2), repeat=depth))
        ends = [p for p in paths if 1 not in p]
        x = {p: (i-3, 2-i*i) for i, p in enumerate(paths)}
        w = {p: (i+1, 4-i) for i, p in enumerate(paths)}
        targets = {p: [[0, F(1, 3)], [F((-1)**i, 5), F(i, 2**depth+4)]]
                   for i, p in enumerate(ends)}
        mean = sum(dot(apply(targets[p], x[p]), w[p], mass) for p in ends)/len(ends)
        wrong = sum(dot(apply(targets[p], x[p]), w[tuple(2-j for j in p)], mass)
                    for p in ends)/len(ends)
        assert mean != wrong
        counts["mismatched_branches_fail"] += 1
        def tree(path):
            if len(path) == depth:
                return [(apply(targets[path], x[path]), F(1))]
            children = []
            for j in (0, 1, 2):
                if j == 1:
                    children.extend([([0, 0], F(1, 31))]*(3**(depth-len(path)-1)))
                else:
                    children.extend((v, a/2) for v, a in tree(path+(j,)))
            return children
        actual = sum(a*dot(value, w[p], mass)
                     for (value, a), p in zip(tree(()), paths, strict=True))
        assert mean == actual
        counts["same_path_pairings"] += 1


def crossing_leaves():
    # A rank-one map at a leaf sends the first slot to the last.
    # Outer layers only copy or zero that map.  One disjoint
    # coordinate at each end makes the raw cross inner product zero.
    mass = [F(1, 11), F(2, 17)]
    weights = [a*s for s in (F(1, 2), F(1, 29), F(1, 2)) for a in mass]
    for depth in range(6):
        paths = list(product(range(3), repeat=depth))
        ends = [p for p in paths if 1 not in p]
        for m in range(1, 5):
            leaf = {p: (i % m, F(i+1, 3*len(ends))) for i, p in enumerate(ends)}
            x = {p: [[(j+1)*(b+1), 0, 1, -1, 0, 0] for b in range(m)]
                 for j, p in enumerate(paths)}
            y = {p: [[0, 0, 2, -2, 0, (j+2)*(a+1)] for a in range(m)]
                 for j, p in enumerate(paths)}
            def act(p, a):
                if p not in leaf:
                    return [0]*6
                t, c = leaf[p]
                if a+t >= m:
                    return [0]*6
                z = x[p][a+t]
                return [0, 0, 0, 0, 0, c*z[0]]
            def accumulate(p):
                if len(p) == depth:
                    return sum(dot(act(p, a), y[p][a], weights) for a in range(m))
                return sum(s*accumulate(p+(j,)) for j, s in enumerate(
                    (F(1, 2), F(1, 19), F(1, 2))))
            expected = sum(c*mass[1]*x[p][a+t][0]*y[p][a][-1]/2
                           for p, (t, c) in leaf.items() for a in range(m-t))/len(ends)
            assert accumulate(()) == expected > 0
            assert all(dot(x[p][t][:2], y[p][0][-2:], mass) == 0
                       for p, (t, _) in leaf.items())
            if depth:
                flipped = sum(dot(act(p, a), y[tuple(2-j for j in p)][a], weights)
                              for p in ends for a in range(m))/len(ends)
                assert flipped != expected
                counts["outer_swap_rejected"] += 1
            counts["crossing_leaf_models"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    rearrangement()
    corrections()
    merge()
    crossing_leaves()
    assert counts["ordinary_retraction_fails"] and counts["unweighted_transpose_fails"]
    info = dict(command=["python", "-B", "-X", "utf8", "operator-powers/check_paired_test.py"], python=platform.python_version(), counts=dict(counts),
                sourceSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),
                dependencies={"check_positive_kernel.py": sha256(
                    (HERE/"check_positive_kernel.py").read_bytes()).hexdigest()},
                scope="Nonuniform finite masses, rational endpoint contractions, scalar columns "
                      "and paired paths including first-to-last maps with Jordan shifts. "
                      "No infinite tower, weak closure or priority claims.")
    lean = lean_record("PairedTest", "Logical escape, eligible color, branch counts and "
                       "iteration of an assumed one-step inclusion; same-path recursion "
                       "given the one-step pairing identity. No operator estimates.")
    for kind, data in [("checks", info), ("lean", lean)]:
        (HERE/f"paired-test-{kind}.json").write_text(
            json.dumps(data, ensure_ascii=False, indent=2)+"\n", encoding="utf8")
    print(counts)
