"""Exact local checks. No simulation of the infinite tower."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import json
import platform
import sys
from check_distributive import solve
from check_join_analytic import recurrence
from check_positive_kernel import lean_record

HERE = Path(__file__).resolve().parent
counts = Counter()


def hermite(p, K, h, d, shifted=True):
    A = K+1
    L, R = 3*p, 3*p*A
    B = A*(R+(2 if shifted else 1)*K+2)
    assert d > B and all(d % j == 0 for j in range(1, A+1))
    nodes = [F(1, i+1) for i in range(L)]
    labels = [(u, j) for u in nodes for j in range(A)]
    phi = [(-A)**i for i in range(d+h*K+1)]
    eps = F(1, 16)
    target = {(u, j, t): (F((i+1)*(j+1)+t, 1+t) if i % 3 != 0 and t >= B else F())
              for i, u in enumerate(nodes) for j in range(A) for t in range(d)}
    state = dict.fromkeys(target, F())
    q = {}
    valuation = {}
    short = {}
    for e in range(B, d+h*K):
        r0 = (e-1) % h + 1 + (h*K if shifted else 0)
        columns = []
        for s in range(R):
            r = r0+h*s
            a, rem = divmod(e+(d-1)*r, h)
            assert not rem and e-r-h*K >= 2*A and a > K
            if shifted:
                assert e-r < d
            assert a not in q and h*(a-K) >= d+2*A
            columns.append((a, r))
        mat = [[comb(a, j)*u**r for a, r in columns] for u, j in labels]
        rhs = [target[u, j, e-h*j]-state[u, j, e-h*j] if e-h*j < d else F()
               for u, j in labels]
        weights = solve(mat, rhs)
        counts['confluent_systems'] += 1
        for (a, r), w in zip(columns, weights, strict=True):
            q[a] = w/eps**r
            valuation[a] = r
            if e < d:
                short[a] = q[a]
            for j in range(A):
                size = d-e+h*j
                if size <= 0:
                    continue
                v = recurrence(phi, a-j, size)
                for u in nodes:
                    base = w*comb(a, j)*u**r
                    for t, c in enumerate(v):
                        state[u, j, e-h*j+t] += base*c
    assert state == target
    # Independent expansion: for 1/(1+Az) use the closed binomial formula.
    # Divide the actual exponent by d, rather than using the chosen r.
    bad = 0
    for u, j in labels:
        full, cut = [F()]*d, [F()]*d
        for a, w in q.items():
            blocks, tail = divmod(h*(a-j), d)
            assert blocks >= valuation[a]
            if blocks > valuation[a]:
                # Unshifted: this summand has zero constant term in eps.
                assert not shifted and blocks == valuation[a]+1
                counts['extra_epsilon_factors'] += int(bool(w))
                continue
            t = blocks+tail
            if t >= d:
                continue
            base = w*comb(a, j)*(eps*u)**blocks
            for l in range(d-t):
                num = base*comb(a-j+l-1, l)*(-A)**l
                full[t+l] += num
                if a in short:
                    cut[t+l] += num
        assert full == [target[u, j, l] for l in range(d)], (
            p,K,h,d,u,j,[(l, x-target[u,j,l]) for l,x in enumerate(full)
                         if x != target[u,j,l]][:3])
        bad += sum(x != y for x, y in zip(full, cut, strict=True))
        counts['verified_jet_coefficients'] += d
    assert K == 0 or bad
    counts['truncated_jet_wrong_coefficients'] += bad
    counts['jet_models'] += 1
    return dict(p=p, K=K, h=h, d=d, B=B, shifted=shifted, columns=R, lostWhenCutAtD=bad)


def slope():
    # Exhaustively compare chain-pair values with a tie-prone unweighted choice.
    from itertools import product
    for m in range(2, 5):
        d, B = 2, 3
        n = (m+1)*(2*d*d+B)
        # Use a rational with denominator larger than m, also ensuring uniqueness.
        weight = 2*d*d*(m+1)+1
        for inp in product((0, 3, 7, n-1), repeat=m):
            for out in product((1, n-9, n-4, n-1), repeat=m):
                if not any(inp[b] < d*d and out[a] >= n-d*d
                           for b in range(m) for a in range(b+1)):
                    continue
                b = max(range(m), key=lambda i: weight*i-(m+1)*inp[i])
                a = max(range(m), key=lambda i: (m+1)*out[i]-weight*i)
                t = b-a
                r = out[a]-inp[b]
                assert t >= 0 and r >= B
                assert all(out[i]-inp[i+t] < r for i in range(m-t) if i != a)
                counts['slope_isolations'] += 1
    # Unweighted maximal gaps for the two diagonal pairs tie; opposite
    # leading coefficients would cancel. A positive slope selects the shift.
    assert [8-1, 9-2] == [7, 7]
    counts['unweighted_tie'] += 1


def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d, a*d+b*c)


def quartet(x):
    a, b = x
    return [(a, b), (-b, a), (-a, -b), (b, -a)]


def weights(d):
    # Integer Gaussian multipliers, common scale 32. For d>=5 cancel the
    # fourth moment as well: 4*(2a)^4 + 16*((1+i)a)^4 = 0.
    pos = [8]+[2]*(d-1)+[32, 6]
    extra = []
    for a in pos:
        extra.extend(quartet((a, 0))[1:])
        if d >= 5:
            extra.extend(quartet((a//2, a//2))*4)
    return [(a, 0) for a in pos[:d]]+[(0, 0)]*(len(extra)+2)+[(32, 0)]+extra+[(6, 0)]


def powers(d):
    u = weights(d)
    D = len(u)
    one, zero = (1, 0), (0, 0)
    # y in M_D(Z[i][T]/T^d), with unit shift. Every r and position
    # determines the unique exponent of T. Thus storing one scalar is exact.
    rows = {(i, i): one for i in range(D)}
    paths = {(i, i): [one]+[zero]*(d-1) for i in range(D)}
    for i in range(D):
        poly = [one]+[zero]*(d-1)
        for end in range(i, D):
            for t in range(1, d):
                poly[t] = add(poly[t], mul(u[end], poly[t-1]))
            paths[i, end] = list(poly)
    assert paths[0, D-1] == [one]+[zero]*(d-1)
    for r in range(1, D+1):
        nxt = {}
        for (i, j), v in rows.items():
            if j+1 < D:
                nxt[i, j+1] = add(nxt.get((i, j+1), zero), v)
            if r-(j-i) < d:
                nxt[i, j] = add(nxt.get((i, j), zero), mul(u[j], v))
        rows = {k: v for k, v in nxt.items() if v != zero}
        if r == D:
            assert not rows
            counts['exact_nilpotent_products'] += 1
            break
        offsets = set()
        for l in range(max(0, r-d+1), r+1):
            for i in range(D-l):
                expected = paths[i, i+l][r-l]
                assert rows.get((i, i+l), zero) == expected
                counts['gaussian_path_blocks'] += 1
                if expected != zero:
                    offsets.add(l)
        for s in range(d):
            first = min(l for l in offsets if r+s-l < d)
            assert first == max(0, r+s-d+1)
            counts['leading_diagonals'] += 1
            if first:
                assert r+s-first == d-1
            if r == D-1 and s == d-1:
                assert {(i, j): v for (i, j), v in rows.items()
                        if r+s-(j-i) < d} == {(0, D-1): one}
                counts['highest_power_identities'] += 1
    return dict(d=d, D=D, multiplierScale=32, cancelledThrough=d-1)


def binomial():
    for n in range(3, 31):
        d, v = n*n, F(1, n)
        for L in range(n+1):
            for j in range(L+1):
                for r in (1, 2):
                    k = (d-1)*r+L+2
                    assert k-j == d*r+L+2-r-j
                    ratio = F(comb(k, j), comb(k, L))
                    if j == L:
                        assert ratio == 1
                    else:
                        assert ratio <= F(L, d)**(L-j)
                    counts['derivative_terms'] += 1
        w = v*(1-v)
        assert (1-w)*w/v == (1-v)*(1-v+v*v)
        assert (v-v*v)/v == 1-v
        counts['two_term_returns'] += 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    jets = [hermite(1, 1, 2, 24, False)]
    jets += [hermite(*s) for s in [(1, 0, 1, 8), (1, 1, 1, 24), (1, 1, 2, 24),
                                  (2, 1, 2, 36), (1, 2, 2, 48), (1, 2, 3, 48)]]
    slope()
    chains = [powers(d) for d in (3, 4, 5, 6)]
    binomial()
    report = dict(command=["python", "-B", "-X", "utf8", "operator-powers/check_hermite_powers.py"], python=platform.python_version(), counts=dict(counts),
                  sourceSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  dependencies={s: sha256((HERE/s).read_bytes()).hexdigest()
                                for s in ['check_distributive.py', 'check_join_analytic.py',
                                          'check_positive_kernel.py']},
                  jetExamples=jets, powerExamples=chains,
                  scope='Isolated exact jets, chain indices, Gaussian-integer path '
                        'identities, and binomial identities. Small d and auxiliary '
                        'weights do not satisfy all size and smallness constraints. '
                        'No estimates for the infinite tower or operator classification.')
    lean = lean_record('HermitePowers', 'Shifted residue, divisibility, exact block extraction, '
                       'first possible diagonal, suffix indices and two-term exponents. '
                       'No confluent matrix inversion, operator estimates or tower limits.')
    for kind, obj in [('checks', report), ('lean', lean)]:
        (HERE/f'hermite-powers-{kind}.json').write_text(
            json.dumps(obj, ensure_ascii=False, indent=2)+'\n', encoding='utf8')
    print(counts)
