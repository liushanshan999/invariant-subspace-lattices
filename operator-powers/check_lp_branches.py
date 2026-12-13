"""Exact finite moment identities for dyadic endpoint/retraction branches."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import platform
import sys

HERE = Path(__file__).resolve().parent
counts = Counter()


def mean(values):
    return sum(values, F())/len(values)


def square(v):
    return mean([x*x for x in v])


def check(terminal):
    depth = len(terminal).bit_length()-1
    assert 2**depth == len(terminal)
    level = {depth: terminal}
    for l in range(depth-1, -1, -1):
        x = level[l+1]
        level[l] = [(a+b)/2 for a, b in zip(x[::2], x[1::2], strict=True)]
    base = level[0][0]
    largest = F()
    for l in range(1, depth+1):
        for k in range(1, l+1):
            stride = 2**(l-k+1)
            before = level[k-1]
            variance = square(level[l])-square(before)
            diff = [u-before[i//stride] for i, u in enumerate(level[l])]
            assert square(diff) == variance
            # Averaging old bits is a strided sum, NOT a contiguous prefix.
            reverse = [mean(level[l][s::stride])-base for s in range(stride)]
            fixed = reverse[stride//2:]  # bit k is 1, all later bits free
            assert mean(reverse) == 0 and square(reverse) <= variance
            assert square(fixed) <= 2*variance
            if variance:
                ratio = square(fixed)/variance
                largest = max(largest, ratio)
                counts['cannot_omit_factor_two'] += int(ratio > 1)
                counts['sharp_cases'] += int(ratio == 2)
            counts['variance_and_fixed_slot_tests'] += 1
    counts['dual_models'] += 1
    return largest


def pairing():
    # Measure-weighted coordinates avoid irrational 2^(1/p) factors.
    # Slot 0 and 2 are the ends, 1 is discarded.
    for depth in range(1, 5):
        X = {b: F((13*i) % 17-8, 7) for i, b in
             enumerate(product(range(3), repeat=depth))}
        W = {b: F((7*i) % 11-5, 5) for i, b in enumerate(X)}
        leaves = {b: F((-1)**i*(i+1), 2**depth) for i, b in
                  enumerate(product((0, 2), repeat=depth))}
        initial = mean([X[b]*W[b]*u for b, u in leaves.items()])
        full = dict(leaves)
        for j in range(depth):
            full = {b: full.get(b, F()) for b in X if 1 not in b[:depth-j-1]}
        value = sum(X[b]*W[b]*u for b, u in full.items())/2**depth
        assert value == initial
        for p in (1, 2, 3, 5):
            branch = mean([abs(X[b])**p for b in leaves])
            total = sum(abs(x)**p for x in X.values())/2**depth
            assert branch < total
            counts['discarded_slot_moments'] += 1
        counts['diagonal_pairings'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    witness = [F(0), F(0), F(-1), F(1)]
    assert check(witness) == 2
    for depth in (1, 2, 3):
        for v in product((F(-1), F(1)), repeat=2**depth):
            check(list(v))
    for depth in range(4, 10):
        check([F((j*j+7*j+3) % 17-8, 8) for j in range(2**depth)])
    pairing()
    out = dict(command=["python", "-B", "-X", "utf8", "operator-powers/check_lp_branches.py"], python=platform.python_version(), counts=dict(counts),
               sourceSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),
               sharp=dict(terminal=[0,0,-1,1], k=1, l=2,
                          unconditionalVariance='1/2', conditionalSecondMoment='1'),
               scope='Exact dyadic scalar checks, fixed-slot bound and coordinate '
                     'pairings only. No limit statement, operator extension or classification.')
    (HERE/'lp-branches-checks.json').write_text(
        json.dumps(out, indent=2, ensure_ascii=False)+'\n', encoding='utf8')
    print(counts)
