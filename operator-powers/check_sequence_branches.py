"""Exact finite diagnostics: physical coordinates vs. the full weighted orbit."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

from check_positive_kernel import lean_record

here = Path(__file__).resolve().parent
counts = Counter()
C = ((1, 2, 0), (-2, 0, 1), (1, 0, 0))
B = ((0, 0, 1), (F(1, 2), 0, F(-1, 2)), (0, 1, 2))


def transpose(a):
    return list(zip(*a, strict=True))


def kron(a, b):
    return [[s*t for s in x for t in y] for x in a for y in b]


def act(a, x):
    return [sum(u*v for u, v in zip(row, x, strict=True) if u and v) for row in a]


def unit(n, i):
    return [int(j == i) for j in range(n)]


def walsh():
    for r in range(1, 5):
        m = 2**r
        for u, v in product(range(m), repeat=2):
            value = sum((-1)**((s & t).bit_count()+(s & u).bit_count()+(t & v).bit_count())
                        for s, t in product(range(m), repeat=2))
            assert value == m*(-1)**((u & v).bit_count())
            counts["flat_spectrum"] += 1


def tower():
    for dual in [False, True]:
        # For the transpose reverse the entire chain, including its first digit.
        A = [unit(3, i) for i in (range(2, -1, -1) if dual else range(3))]
        D = transpose(A)
        weights = [F(1, 4), F(1, 8)]
        if dual:
            weights.reverse()
        for depth in range(1, 4):
            A = kron(transpose(B)[::-1] if dual else C, A)
            D = kron([row[::-1] for row in transpose(C)] if dual else B, D)
            join = F(1, 2**(4+depth*depth))
            weights = weights+[join]+weights+[join]+weights
            n = len(A)
            for i in range(n):
                assert act(D, act(A, unit(n, i))) == unit(n, i)
                counts["inverse_columns"] += 1
            # Build the physical operator first; recover the polynomial
            # by triangular elimination and apply it by Horner in physical space.
            T = transpose([act(D, [0]+[w*v for w, v in zip(weights, col[:-1], strict=True)])
                           for col in transpose(A)])
            if not dual:
                stored[depth] = T
            else:
                assert T == transpose(stored[depth])
                counts["physical_transposes"] += 1
            for v in [(0, 0, 1), (0, 2, -1), (-1, 2, 1)]:
                x = list(v)+[0]*(n-3)
                start = act(A, x)
                r = next(i for i, a in enumerate(start) if a)
                for i in range(3):
                    z = unit(n, i)
                    j = (n//3-1) if dual else (n//3-1)//2
                    z[3*j+i] = -F(1, 2**depth)
                    residual = act(A, z)
                    assert not any(residual[:3])
                    column, coeffs = start, []
                    for t in range(r, n):
                        c = F(residual[t])/column[t]
                        coeffs.append(c)
                        residual = [a-c*b for a, b in zip(residual, column, strict=True)]
                        column = [0]+[a*b for a, b in zip(column[:-1], weights, strict=True)]
                    assert not any(residual)
                    got = [0]*n
                    for c in reversed(coeffs):
                        got = [a+c*b for a, b in zip(act(T, got), x, strict=True)]
                    assert got == z
                    assert sum(abs(a-b) for a, b in zip(got, unit(n, i), strict=True)) == F(1, 2**depth)
                    counts["physical_orbit_hits"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    stored = {}
    walsh()
    tower()
    record = dict(command=["python", "-B", "-X", "utf8", "operator-powers/check_sequence_branches.py"], counts=dict(counts),
                  sourceSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  scope="Finite rational orbits through dimension 81, not infinite cyclicity.")
    lean = lean_record("SequenceBranches", "Finite head corrections, doubling and row recursion only.")
    for name, result in [("checks", record), ("lean", lean)]:
        (here/f"sequence-branches-{name}.json").write_text(
            json.dumps(result, indent=2, ensure_ascii=False)+"\n", encoding="utf8")
    print(counts)
