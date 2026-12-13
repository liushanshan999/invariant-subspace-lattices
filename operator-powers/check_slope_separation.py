"""Exhaust finite supports, including ties, and certify the general Nat lemma."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import platform
import sys

from check_positive_kernel import lean_record

HERE = Path(__file__).resolve().parent
counts = Counter()


def supports(m, c):
    grid = list(product(range(m), range(c + 1)))
    for mask in range(1, 1 << len(grid)):
        points = [(u, i) for h, (u, i) in enumerate(grid) if mask >> h & 1]
        near = min((u for u, i in points if i < c), default=m)
        if near == m:
            continue
        cost = min(i + c*u for u, i in points)
        ties = sorted((u, i) for u, i in points if i + c*u == cost)
        yield points, near, ties


def check(m, c):
    B = 2
    H = (m + 1)*c + B
    cases = list(supports(m, c))
    for (x, a, tx), (y, b, ty) in product(cases, repeat=2):
        if a+b >= m:
            continue
        counts["witnessed"] += 1
        counts["tied_minimum"] += int(len(tx) > 1 or len(ty) > 1)
        (u, i), (v, j) = tx[0], ty[0]
        power = H-1-i-j
        shift = m-1-u-v
        assert power >= B and 0 <= shift < m
        # Evaluate the actual chain and Jordan shifts, not the cost comparison.
        hits = [(xx, yy) for xx in x for yy in y
                if m-1-xx[0]-shift == yy[0] and xx[1]+power == H-1-yy[1]]
        assert hits == [((u, i), (v, j))]
        if len(tx) > 1 and len(ty) > 1:
            alt = tx[-1][0] + ty[0][0]
            if alt < m and tx[0][0]+ty[-1][0] == alt:
                assert tx[-1][1]+ty[0][1] == tx[0][1]+ty[-1][1]
                counts["opposite_ties_collide"] += 1


if __name__ == "__main__":
    models = [(1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1)]
    for model in models:
        check(*model)
    assert counts["opposite_ties_collide"] > 0
    # m=3,c=1; X=Y={(0,1),(1,0)}. Opposite choices hit two terms.
    x = {(0, 1): 1, (1, 0): 1}
    y = {(0, 1): 1, (1, 0): -1}
    def pairing(diag, gap):
        return sum(x[u, i]*y[v, j] for u, i in x for v, j in y
                   if u+v == diag and i+j == gap)
    assert pairing(1, 1) == 0 and pairing(0, 2) == 1
    info = dict(command=["python", "-B", "-X", "utf8", "operator-powers/check_slope_separation.py"],
                python=platform.python_version(), counts=dict(counts), models=models,
                sourceSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),
                dependencies={"check_positive_kernel.py": sha256(
                    (HERE / "check_positive_kernel.py").read_bytes()).hexdigest()},
                scope="All nonempty support pairs in m by (c+1) grids satisfying the near-end witness. "
                      "Unit shifts with H=(m+1)c+2. Signed cancellation example m=3,c=1.")
    lean = lean_record("SlopeSeparation", "Arbitrary support predicates with a near-end witness: "
                       "existence, permitted diagonal, exponent and strict uniqueness. "
                       "No analytic norm, chain construction or infinite-dimensional limit.")
    for kind, data in [("checks", info), ("lean", lean)]:
        (HERE / f"slope-separation-{kind}.json").write_text(
            json.dumps(data, ensure_ascii=False, indent=2)+"\n", encoding="utf8")
    print(counts)
