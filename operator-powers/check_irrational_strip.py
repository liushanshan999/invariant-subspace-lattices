"""Exact finite checks for the companion-step calculations in irrational-strip.md.

This checks rational coefficient identities and coordinate formulas in selected
finite blocks. It does not certify the infinite tower, norm estimates, or the
Bang sign-selection lemma.
"""
from __future__ import annotations

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

from check_positive_kernel import lean_record

HERE = Path(__file__).resolve().parent
counts = {
    "prefix_filtration_cases": 0,
    "zero_slot_compression_cases": 0,
    "last_slot_formula_cases": 0,
    "plus_cone_cases": 0,
    "minus_cone_cases": 0,
    "grouped_cancellation_cases": 0,
    "power_identity_columns": 0,
    "broken_prefix_detected": 0,
    "changed_generator_detected": 0,
    "intertwiner_PY_columns": 0,
    "intertwiner_PX_columns": 0,
    "intertwiner_PR_columns": 0,
    "intertwiner_PS_columns": 0,
    "intertwiner_entry_columns": 0,
    "wrong_gamma_detected": 0,
    "endpoint_monomial_entries": 0,
}


def clean(v):
    return {k: x for k, x in v.items() if x}


def add_into(out, key, value):
    out[key] = out.get(key, F(0)) + value
    if not out[key]:
        del out[key]


def add(a, b):
    out = dict(a)
    for key, value in b.items():
        add_into(out, key, value)
    return clean(out)


def scale(a, c):
    return clean({key: c * value for key, value in a.items()})


def vector_equal(a, b):
    return clean(a) == clean(b)


def poly_mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_truncate(a, degree):
    return (a + [F(0)] * (degree + 1))[: degree + 1]


def factor_poly(alpha, beta):
    return [F(1), -alpha, beta]


def product_poly(factors):
    p = [F(1)]
    for alpha, beta in factors:
        p = poly_mul(p, factor_poly(alpha, beta))
    return p


def congruent(a, b, degree):
    return poly_truncate(a, degree - 1) == poly_truncate(b, degree - 1)


def slot_vector(slot, coeffs):
    return clean({(slot, i): c for i, c in enumerate(coeffs) if c})


def slot_component(v, slot):
    return clean({(0, i): c for (j, i), c in v.items() if j == slot})


def apply_t_polynomial(v, d, tscale):
    out = {}
    for i, c in v.items():
        if i + 1 < d:
            add_into(out, i + 1, c * tscale)
    return clean(out)


def apply_intertwiner(v, d, tscale, kappa, gammas):
    out = {}
    for (slot, i), c in v.items():
        if slot == 0:
            add_into(out, i, c * kappa)
        elif slot % 2 == 1:
            ell = (slot - 1) // 2
            if ell < len(gammas) and i + 2 * ell + 1 < d:
                add_into(out, i + slot, c * gammas[ell] * tscale**slot)
    return clean(out)


def apply_x(v, d, tscale):
    out = {}
    for (slot, i), c in v.items():
        if i + 1 < d:
            add_into(out, (slot, i + 1), c * tscale)
    return clean(out)


def apply_y(v, d, D, tscale, kappa, factors):
    out = {}
    for (slot, i), c in v.items():
        # The one-slot forward shift.
        if slot + 1 < D:
            add_into(out, (slot + 1, i), c * kappa)

        # End-slot diagonal terms.
        if slot == 0 and i + 1 < d:
            add_into(out, (0, i + 1), -c * tscale)
        if slot == D - 1 and i + 1 < d:
            add_into(out, (D - 1, i + 1), c * tscale)

        # Each interior pair has its real companion diagonal and back edge.
        if 1 <= slot <= D - 2:
            pair = (slot - 1) // 2
            alpha, beta = factors[pair]
            odd = 2 * pair + 1
            even = odd + 1
            if slot == even and i + 1 < d:
                add_into(out, (slot, i + 1), c * alpha * tscale)
            if slot == even and i + 2 < d:
                add_into(out, (odd, i + 2), -c * beta * tscale**2 / kappa)
    return clean(out)


def power(op, v, n):
    for _ in range(n):
        v = op(v)
    return v


def check_case(d, factors, tscale, kappa, *, gap_pair=None, broken=False):
    nu = len(factors)
    D = 2 * nu + 2
    assert nu >= d and 2*kappa <= 1-tscale
    assert all(abs(a) <= 2*kappa and 0 <= b <= kappa**2 for a, b in factors)
    assert congruent(poly_mul([F(1), F(0), F(-1)], product_poly(factors)), [F(1)], d)
    e0 = {(0, 0): F(1)}
    X = lambda v: apply_x(v, d, tscale)
    Y = lambda v: apply_y(v, d, D, tscale, kappa, factors)
    y_powers = [e0]
    for _ in range(D - 1):
        y_powers.append(Y(y_powers[-1]))
    g = [[power(X, y_powers[j], i) for j in range(D)] for i in range(d)]

    # Prefix filtration. Check the operator on every basis vector, then the
    # exact leading-slot value on the first cyclic vector.
    physical = [(j, i) for j in range(D) for i in range(d)]
    images = [add(X({key: F(1)}), Y({key: F(1)})) for key in physical]
    prefix = [F(1)]
    for l, (alpha, beta) in enumerate(factors, start=1):
        prefix = poly_mul(prefix, factor_poly(alpha, beta))
        b = 2 * l + 1
        f = poly_mul([F(1), F(1)], prefix)
        for idx, v in enumerate(images):
            yv = Y(v)
            images[idx] = add(add(Y(yv), scale(X(yv), -alpha)), scale(X(X(v)), beta))
            assert all(s >= b for s, _ in images[idx]), (d, l, b, physical[idx])
            counts["prefix_filtration_cases"] += 1
        image = {}
        for u, coeff in enumerate(f[: d]):
            if coeff:
                image = add(image, scale(power(X, y_powers[b - u], u), coeff))
        expected = {(b, 0): kappa**b}
        assert images[0] == image == expected, (d, l, b, image, expected)

    # Check every column of Y in the cyclic basis, including its endpoint.
    for i in range(d):
        for j in range(D):
            assert Y(g[i][j]) == (g[i][j + 1] if j + 1 < D else {})

    # Formula for the old block in the final physical slot.
    for i in range(d):
        lhs = {}
        for u in range(d - i):
            lhs = add(lhs, g[i + u][D - 1 - u])
        rhs = slot_vector(D - 1, [F(0)] * i + [kappa ** (D - 1) * tscale**i])
        assert vector_equal(lhs, rhs), (d, i, lhs, rhs)
        counts["last_slot_formula_cases"] += 1

    # Solve the block triangular basis conversion in physical coordinates.
    # Form R column-by-column, independently of any endpoint formulas.
    def expand(v):
        v = dict(v)
        coeffs = {}
        while v:
            j, i = max(v)
            c = v[j, i] / (kappa**j * tscale**i)
            coeffs[i, j] = c
            v = add(v, scale(g[i][j], -c))
        return coeffs

    R = {}
    for key in physical:
        column = {}
        for (i, j), c in expand({key: F(1)}).items():
            if i == d-1 and j+1 < D:
                column = add(column, scale(g[0][j+1], c))
        R[key] = column
    # Sum of absolute matrix entries bounds the Hilbert operator norm.
    budget = sum(abs(c) for col in R.values() for c in col.values())
    epsilon = 2*kappa / (1 + budget)
    gammas = [F(1)]
    for _, beta in factors:
        gammas.append(gammas[-1] * beta / kappa**2)
    if d >= 4:
        # A wrong weight in slot 3 must break even-slot cancellation.
        bad = gammas.copy()
        bad[1] += F(1, 7)
        assert apply_intertwiner(Y({(2, 0): F(1)}), d, tscale, kappa, bad)
        counts["wrong_gamma_detected"] += 1

    # Exact column checks for P Y = 0, P X = t P, P R = 0, P S = t P,
    # and P applied to the distinguished slot-1 inclusion equals t.
    for key in physical:
        basis = {key: F(1)}
        p_basis = apply_intertwiner(basis, d, tscale, kappa, gammas)
        py = apply_intertwiner(Y(basis), d, tscale, kappa, gammas)
        assert not py, (d, key, "P Y")
        counts["intertwiner_PY_columns"] += 1
        px = apply_intertwiner(X(basis), d, tscale, kappa, gammas)
        assert px == apply_t_polynomial(p_basis, d, tscale), (d, key, "P X")
        counts["intertwiner_PX_columns"] += 1
        pr = apply_intertwiner(R[key], d, tscale, kappa, gammas)
        assert not pr, (d, key, "P R")
        counts["intertwiner_PR_columns"] += 1
        ps = apply_intertwiner(
            add(X(basis), scale(R[key], epsilon)), d, tscale, kappa, gammas
        )
        assert ps == apply_t_polynomial(p_basis, d, tscale), (d, key, "P S")
        counts["intertwiner_PS_columns"] += 1
        if key[0] == 1:
            assert p_basis == apply_t_polynomial(
                {key[1]: F(1)}, d, tscale
            ), (d, key, "P E1")
            counts["intertwiner_entry_columns"] += 1

    columns = {key: add(X({key: F(1)}), scale(R[key], epsilon)) for key in physical}

    def S(v):
        out = {}
        for key, c in v.items():
            for row, entry in columns[key].items():
                add_into(out, row, c*entry)
        return out

    for key in physical:
        v = {key: F(1)}
        assert power(S, v, d) == scale(Y(v), epsilon)
        counts['power_identity_columns'] += 1
    for sign, slot in [(1, D-1), (-1, 0)]:
        # Read S^k in the unsigned t-chain coordinates at either endpoint.
        for i in range(d):
            v = {(slot, i): tscale**i}
            for k in range(d*D + 1):
                for h in range(d):
                    stop = d-1-i if sign > 0 else h
                    expected = sum((sign*epsilon)**q for q in range(stop+1)
                                   if h-i+(d-1)*q == k)
                    assert v.get((slot, h), 0) / tscale**h == expected, (sign, i, h, k)
                    counts["endpoint_monomial_entries"] += 1
                v = S(v)
        if sign < 0 and d % 2:
            continue
        for i in range(d):
            v = {(slot, i): (sign*tscale)**i}
            assert all(c * sign**(a+d*b) >= 0 for (a,b),c in expand(v).items())
            for k in range(d*D + 1):
                for r in range(d):
                    value = v.get((slot, r), 0) / (sign*tscale)**r
                    assert value >= int(r == i+k), (d, sign, i, r, k, value)
                counts['plus_cone_cases' if sign > 0 else 'minus_cone_cases'] += 1
                v = scale(S(v), sign)
            assert not v
        if d == 2 and not broken:
            # e = f - tf, hence f = e + te; phi_s(f) = 0, phi_s(stf) = 1.
            f = {(slot, 0): F(1), (slot, 1): tscale}
            image = scale(S(f), sign)
            phi = lambda z: sign*(z.get((slot, 1), 0)/tscale-z.get((slot, 0), 0))
            assert phi(image) == 1-epsilon < phi(scale(X(f), sign)) == 1
            counts['changed_generator_detected'] += 1
    if gap_pair is None:
        return
    q = 1+2*gap_pair
    assert factors[gap_pair] == (0, 0)
    for direction, group in [(1, factors[:gap_pair]), (-1, factors[gap_pair+1:])]:
        ok = congruent(poly_mul([F(1), F(direction)], product_poly(group)), [F(1)], d)
        assert ok != broken
        if ok:
            counts['grouped_cancellation_cases'] += 1
    if broken:
        # The total product is unchanged, but Y^q is no longer pure and
        # the physical compression of S^(d-1) has a spurious coefficient.
        assert y_powers[q] != {(q, 0): kappa**q}
        assert power(S, {(q, 0): F(1)}, d-1).get((q, 0), 0) != 0
        counts['broken_prefix_detected'] += 1
        return
    for j in range(D):
        assert slot_component(y_powers[j], q) == (scale(e0, kappa**q) if j==q else {})
    for i in range(d):
        v = {(q, i): F(1)}
        old = {(0, i): F(1)}
        for k in range(d*D + 1):
            assert slot_component(v, q) == old, (d, i, k)
            counts['zero_slot_compression_cases'] += 1
            v, old = S(v), X(old)
        assert not v


def main():
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are required.")
    for d in (2, 3):
        m = 10
        beta = F(m + 1, 2*m*m)
        factors = [(F(1,m), beta)]*m + [(F(0), F(0))] + [(F(-1,m), beta)]*m
        check_case(d, factors, F(1,3), F(1,4), gap_pair=m)
        factors[0], factors[-1] = factors[-1], factors[0]
        check_case(d, factors, F(1,3), F(1,4), gap_pair=m, broken=True)
    # (1-z^2)(1+z^2/16)^16 is 1 mod z^4. There is no blank slot here.
    check_case(4, [(F(0), F(1,16))]*16, F(1,3), F(1,4))
    # Each +/- pair has an even product; the quadratic coefficients sum to 1.
    # The slot-3 coefficient now depends on the order of the factors.
    varied = [(sign*F(1,10), b) for b in [F(3,50), F(1,20)]*5 for sign in (-1,1)]
    for order in (varied, varied[::-1]):
        check_case(4, order, F(1,3), F(1,4))

    info = {
        "command": "python -B -X utf8 operator-powers/check_irrational_strip.py",
        "python": __import__("platform").python_version(),
        "counts": counts,
        "sourceSHA256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": (
            "Exact Fraction checks of companion-step prefix filtering, the end-slot "
            "formula, endpoint inequalities, the explicit companion intertwiner on every "
            "matrix column, and separated Taylor-factor cancellation. Checks are on selected "
            "finite blocks only. No tower limit, analytic norm-growth proof, Bang lemma, "
            "or literature priority claim."
        ),
    }
    (HERE / "irrational-strip-checks.json").write_text(
        json.dumps(info, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    lean = lean_record(
        "IrrationalStrip",
        "Ten local lemmas: chain iteration and exit stability; slot-power compression "
        "and finite polynomial read-out under explicit hypotheses; finite natural-number "
        "budget lemma; intertwining for powers and polynomials and a two-step entry "
        "identity. No proof of the companion matrix hypotheses, real norm estimates, "
        "tower limit, analytic growth or orbit statement."
    )
    (HERE / "irrational-strip-lean.json").write_text(
        json.dumps(lean, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(info, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
