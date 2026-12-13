"""Exact local algebra checks for atomic-join.md.

These checks cover finite polynomial identities and coordinate bookkeeping only.
They do not prove the infinite-dimensional construction or invariant-lattice claim.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
from check_distributive import eye, inverse, madd, mm, mpow, mscale, zeros
from check_positive_kernel import lean_record
import json
import platform
import random

HERE = Path(__file__).resolve().parent
counts = Counter()


def add(x, y):
    out = dict(x)
    for k, v in y.items():
        out[k] = out.get(k, F(0)) + v
        if not out[k]:
            del out[k]
    return out


def mul(x, y, d, h):
    out = {}
    for (i, j), a in x.items():
        for (k, ell), b in y.items():
            if i+k < d and j+ell < h:
                out[(i+k, j+ell)] = out.get((i+k, j+ell), F(0)) + a*b
    return {k: v for k, v in out.items() if v}


def power(x, n, d, h):
    out = {(0, 0): F(1)}
    for _ in range(n):
        out = mul(out, x, d, h)
    return out


def inv_s_unit(x, d):
    # Inverse of a polynomial in s, represented in the truncated s ring.
    c = x.get((0, 0), F(0))
    assert c
    out = {(0, 0): 1/c}
    for n in range(1, d):
        out[(n, 0)] = -sum(x.get((j, 0), 0)*out.get((n-j, 0), 0)
                           for j in range(1, n+1))/c
    return out


def check_interpolation(d, h, k, B, seed):
    rng = random.Random(seed)
    # u is a unit depending only on s; V is genuinely bivariate.
    u = {(0, 0): F(2), (1, 0): F(-1, 3)}
    V = {(0, 0): F(1, 2), (0, 1): F(-2, 3),
         (1, 1): F(1, 5), (2, 0): F(-1, 7)}
    D = {(0, 0): F(rng.randint(-3, 3), 5),
         (1, 1): F(rng.randint(-3, 3), 7),
         (2, 0): F(rng.randint(-3, 3), 11)}
    invu = inv_s_unit(u, d)
    tuV = mul({(0, 1): F(1)}, V, d, h)
    L = {}
    for j in range(h):
        exponent = B+(h-1-j)*k
        if exponent >= d:
            continue
        term = {(exponent, 0): F((-1)**j*(j+1))}
        term = mul(term, D, d, h)
        term = mul(term, power(invu, j+2, d, h), d, h)
        term = mul(term, power(tuV, j, d, h), d, h)
        L = add(L, term)
    sk_u = {(k, 0): 1}
    sk_u = mul(sk_u, u, d, h)
    tV = tuV
    v = add(sk_u, tV)
    lhs = mul(mul(L, v, d, h), v, d, h)
    expected = {(B+(h+1)*k+i, j): c for (i, j), c in D.items()
                if c and B+(h+1)*k+i < d and j < h}
    assert lhs == expected, (d, h, k, B, lhs, expected)
    counts["bivariate_interpolation_cases"] += 1

    # Two targeted mutants: omit the final summand, or change its coefficient.
    if h >= 2:
        # The last term has coefficient (-1)^(h-1) h.
        assert term
        for label, delta in (("omitted", -1), ("changed", F(1, h))):
            bad = add(L, {j: delta*c for j, c in term.items()})
            assert mul(mul(bad, v, d, h), v, d, h) != expected
            counts[label+"_term_mutants_detected"] += 1


def matmul(a, b):
    n = len(a)
    return [[sum(a[i][k]*b[k][j] for k in range(n)) for j in range(n)]
            for i in range(n)]


def check_telescoping():
    I = [[1, 0], [0, 1]]
    r0 = [[0, 1], [0, 0]]
    r1 = [[0, 0], [1, 0]]
    L0 = [[I[i][j]+r0[i][j] for j in range(2)] for i in range(2)]
    L1 = [[I[i][j]+r1[i][j] for j in range(2)] for i in range(2)]
    product = matmul(L0, L1)
    naive = [[r0[i][j]+r1[i][j] for j in range(2)] for i in range(2)]
    correct = matmul(L0, r1)
    rhs = [[r0[i][j]+correct[i][j] for j in range(2)] for i in range(2)]
    assert [[product[i][j]-I[i][j] for j in range(2)] for i in range(2)] == rhs
    assert rhs != naive
    counts["telescoping_cross_terms"] += 1
    counts["naive_sum_counterexamples"] += 1


def algebra_rank(a):
    """Row reduce the vectorized powers 1, a, ..., a^(h-1) over Q."""
    basis = {}
    v = eye(len(a))
    for _ in range(len(a)):
        row = [x for line in v for x in line]
        for i, x in enumerate(row):
            if not x:
                continue
            if i not in basis:
                basis[i] = [y/x for y in row]
                break
            row[:] = [y-x*z for y, z in zip(row, basis[i], strict=True)]
        v = mm(v, a)
    return len(basis)


def check_constant_quotient():
    for h in range(1, 8):
        c = eye(h)
        for i in range(1, h):
            c[i][i-1] = F(i+1, 2)
        ci = inverse(c)
        for t in range(1, h+1):
            n = zeros(h, h)
            for i in range(h-1):
                if (i+1) % t:
                    n[i][i+1] = F(i+1)
            r = mm(mm(c, n), ci)
            a = madd(mscale(2, eye(h)), r)
            parent = algebra_rank(a)
            assert parent == t
            for k in range(1, h+3):
                # b(2+x) = -3 + x^k (2 - x + x^2).
                unit = madd(mscale(2, eye(h)), madd(mscale(-1, r), mm(r, r)))
                b = madd(mscale(-3, eye(h)), mm(mpow(r, k), unit))
                diff = parent-algebra_rank(b)
                assert diff == t-(t+k-1)//k, (h, t, k, diff)
                counts["constant_quotient_ranks"] += 1
                if t < h:
                    counts["degenerate_constant_cases"] += 1
                if diff != h-(h+k-1)//k:
                    counts["ambient_size_mutants_detected"] += 1
                if diff != t-t//k:
                    counts["floor_mutants_detected"] += 1
    assert counts["ambient_size_mutants_detected"] and counts["floor_mutants_detected"]


def check_coordinate_and_batch():
    rng = random.Random(19)
    for p in (1, 2, 3, 5):
        for a in (F(1), F(1, 2), F(1, 4)):
            u = [F(rng.randint(-4, 4), 7) for _ in range(4)]
            v = [F(rng.randint(-4, 4), 7) for _ in range(4)]
            c = [F(rng.randint(-4, 4), 7) for _ in range(3)]
            # Nontrivial G: upper bidiagonal with ones on both diagonals.
            def G(w):
                return [x+y for x, y in zip(w, w[1:]+[F()])]
            def mass(w):
                return sum(abs(x)**p for x in w)
            diff = [a*x for x in G([x-y for x, y in zip(u, v)])]
            aux = G(v)+[x+a*y for x, y in zip(diff, G(v))]+c
            assert aux == G(v)+[a*x for x in G(u)]+c
            lhs = mass(aux)
            alpha = a**p/(1+a**p)
            rhs = (1+a**p)*(alpha*mass(G(u))+(1-alpha)*mass(G(v)))+mass(c)
            assert lhs == rhs
            # Scalar instance of (12): C_m=1, no geometric correction.
            # Raise both sides to p after replacing a negative lower bound by 0.
            for x, y in product(range(-4, 5), repeat=2):
                lower = max(0, abs(y)-alpha*abs(x-y))
                assert lower**p <= (alpha*abs(x)**p+(1-alpha)*abs(y)**p)
                counts["distance_descent_scalar"] += 1
            counts["coordinate_norm_identities"] += 1
    for a, p, L in ((F(1, 3), 1, 4), (F(1, 2), 2, 5),
                     (F(1, 4), 3, 7), (F(1, 2), 1, 9)):
        alpha = a**p/(1+a**p)
        nu = F(1)
        weights = []
        for _ in range(L):
            weights.append(nu*alpha)
            nu *= 1-alpha
        assert sum(weights)+nu == 1
        assert all(w >= 0 for w in weights) and nu >= 0
        counts["branch_mass_recurrences"] += 1
        # Paths ordered from the oldest decision to the newest. A read at j
        # uses v before j, u at j, and averages all subsequent decisions.
        values = {}
        for w in product((0, 1), repeat=L):
            first_one = next((i for i, bit in enumerate(w) if bit), None)
            values[w] = F(0) if first_one is None else F(first_one+1)**p
        def weighted(post):
            return alpha**sum(post)*(1-alpha)**(len(post)-sum(post))
        total = sum(weighted(w)*z for w, z in values.items())
        reads = [sum(weighted(post)*values[(0,)*j+(1,)+post]
                     for post in product((0, 1), repeat=L-j-1)) for j in range(L)]
        recovered = sum(w*z for w, z in zip(weights, reads))+nu*values[(0,)*L]
        assert total == recovered
        reversed_reads = sum(w*z for w, z in zip(reversed(weights), reads))
        assert reversed_reads != total
        counts["partitioned_paths"] += len(values)
        counts["reversed_endpoint_weights_detected"] += 1


if __name__ == "__main__":
    # Nontrivial and boundary truncation cases, including t^h cutoff.
    for args in ((8, 1, 0, 0), (12, 3, 0, 2), (18, 2, 2, 1),
                 (24, 3, 2, 1), (30, 4, 3, 2),
                 (40, 5, 4, 1), (40, 4, 5, 0)):
        check_interpolation(*args, seed=sum(args))
    check_telescoping()
    check_coordinate_and_batch()
    check_constant_quotient()
    info = dict(command=["python", "-B", "-X", "utf8", "operator-powers/check_atomic_join.py"],
                python=platform.python_version(), counts=dict(counts),
                sourceSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),
                scope="Exact rational checks of finite truncated-ring interpolation, "
                      "a noncommuting telescoping example, coordinate/batch identities, "
                      "and ranks of the two constant matrix algebras in (28). "
                      "Not a proof of the infinite-dimensional construction.")
    lean = lean_record("AtomicJoin", "Coefficient cancellation and exponent alignment "
                       "for (15), telescoping additive maps for (7a), and the arithmetic "
                       "nilpotence threshold in (28). No analytic limits.")
    for kind, record in [("checks", info), ("lean", lean)]:
        (HERE / f"atomic-join-{kind}.json").write_text(
            json.dumps(record, ensure_ascii=False, indent=2)+"\n", encoding="utf8")
    print(counts)
