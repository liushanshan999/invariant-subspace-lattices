"""Finite checks for orbit-join.md, using rational changes of basis and actual powers."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import platform

from check_distributive import eye, inverse, mm, mpow, madd, mscale, zeros, solve
from check_positive_kernel import lean_record

HERE = Path(__file__).resolve().parent
counts = Counter()


def norm(a):
    return max(sum(map(abs, r)) for r in [*a, *zip(*a)])


def col(a, j):
    return [[row[j]] for row in a]


def combine(a, b, scale=F(1)):
    return madd(a, mscale(scale, b))


def put(a, i, v):
    for row, (x,) in zip(a, v, strict=True):
        row[i] = x


def check_row(d, width, conversion, A, B, m):
    # Deliberately short periods: this tests identities, not small coupling.
    rows = m+1 if conversion else d
    size = rows*width
    ident = eye(size)
    gap, rho, g = F(1, 2**13), F(17, 16), F(1, 8)
    basis = zeros(size, size)
    old = eye(d)
    for i in range(1, d):
        old[i-1][i] = F(i, 3)
    def h(j, i):
        return col(basis, j*width+i) if j < rows else zeros(size, 1)
    def unit(j, i):
        return col(ident, j*width+i) if j < rows else zeros(size, 1)
    def inside(j, i):
        return i < d if conversion else j+i < d
    def scale(j):
        return g*4**(j-1) if conversion else g
    for j in range(rows):
        for i in range(width):
            if not inside(j, i):
                v = mscale(gap*rho**i, unit(j, i))
            elif j == 0:
                v = col(old, i)+zeros(size-d, 1)
            else:
                v = combine(mscale(A, h(j-1, i)), h(j-1, i+1), B)
                v = combine(v, unit(j, i), scale(j))
            put(basis, j*width+i, v)
    shift = zeros(size, size)
    for i in range(size-1):
        shift[i+1][i] = F(1)
    w = mm(mm(basis, shift), inverse(basis))
    power = mpow(w, width)
    assert mpow(w, size) == zeros(size, size)
    assert norm(mpow(w, size-1)) > 0
    counts["cyclic_nilpotent_matrices"] += 1
    for i in range(d):
        target = mscale(A, h(0, i))
        if i+1 < d:
            target = combine(target, h(0, i+1), B)
        got = mm(power, h(0, i))
        error = combine(got, target, -1)
        exact = mscale(g, unit(1, i))
        if i == d-1:
            exact = combine(exact, h(0, d), B) if conversion else h(1, i)
        assert error == exact
        counts["copy_columns"] += 1
    for j in range(rows):
        for i in range(width):
            if j == 0 and i < d:
                continue
            v = unit(j, i)
            if not inside(j, i):
                one = (mscale(rho, unit(j, i+1)) if i+1 < width else
                       mscale(1/(gap*rho**i), h(j+1, 0)))
                jump = unit(j+1, i)
            else:
                if inside(j, i+1):
                    one = unit(j, i+1)
                else:
                    one = combine(combine(h(j, i+1), h(j-1, i+1), -A),
                                  h(j-1, i+2), -B)
                    one = mscale(1/scale(j), one)
                if conversion and j+1 == rows:
                    jump = mscale(-1/scale(j), combine(mscale(A, h(j, i)), h(j, i+1), B))
                    assert jump != zeros(size, 1)
                    counts["missing_last_row_detected"] += 1
                elif inside(j+1, i):
                    jump = mscale(scale(j+1)/scale(j), unit(j+1, i))
                else:
                    jump = mscale(1/scale(j), combine(h(j+1, i), h(j, i+1), -B))
                    assert jump != zeros(size, 1)
                    counts["missing_fan_edge_detected"] += 1
            assert mm(w, v) == one, (j, i, "step")
            assert mm(power, v) == jump, (j, i, "jump")
            counts["noncopy_columns"] += 1
    if conversion:
        C = norm(old)
        assert 2**m*C <= scale(m)
        last = [line[m*width:m*width+d] for line in power]
        assert norm(last) <= 6 and norm(power) < 20
        counts["last_row_bounds"] += 1
        floor = zeros(d, d)
        for i in range(1, d):
            floor[i][i-1] = F(1)
        old_T = mm(mm(old, floor), inverse(old))
        affine = combine(mscale(A, eye(d)), old_T, B)
        assert [r[:d] for r in power[:d]] == affine
        leak = [r[d:] for r in power[:d]]
        assert norm(leak) <= 2**(m+1)*C/scale(m)
        # Verify the returned block itself, not just its bound.
        exact = mscale(-1/scale(m), mm(mpow(affine, m+1), old))
        assert [r[m*width:m*width+d] for r in power[:d]] == exact
        assert all(not any(r[d:m*width]+r[m*width+d:]) for r in power[:d])
        counts["transpose_return_blocks"] += 1
        if norm(leak):
            counts["false_zero_return_detected"] += 1


def poly_eval(a, coeffs):
    out = zeros(len(a), len(a))
    power = eye(len(a))
    for value in coeffs:
        out = combine(out, power, value)
        power = mm(power, a)
    return out


def check_polynomial_conversion(d, coeffs, width, rows=5):
    """Check the polynomial row-head identities using an actual conjugated shift."""
    degree = len(coeffs)-1
    L = max(F(2), sum(map(abs, coeffs), F()))
    assert width > d+degree+2 and degree < d
    size = rows*width
    gap, rho, g1 = F(1, 4096), F(33, 32), F(1, 16)
    assert rho**(d+degree) <= 2
    old = eye(d)
    for i in range(1, d):
        old[i-1][i] = F(i, 3)

    basis = zeros(size, size)
    ident = eye(size)

    def unit(j, i):
        return col(ident, j*width+i)

    def h(j, i):
        return col(basis, j*width+i)

    for j in range(rows):
        for i in range(width):
            if j == 0 and i < d:
                value = col(old, i)+zeros(size-d, 1)
            elif j > 0 and i < d:
                value = zeros(size, 1)
                for s, a_s in enumerate(coeffs):
                    value = combine(value, h(j-1, i+s), a_s)
                value = combine(value, unit(j, i), g1*(2*L)**(j-1))
            else:
                value = mscale(gap*rho**i, unit(j, i))
            put(basis, j*width+i, value)

    shift = zeros(size, size)
    for i in range(size-1):
        shift[i+1][i] = F(1)
    inv_basis = inverse(basis)
    y = mm(mm(basis, shift), inv_basis)
    actual = mpow(y, width)
    assert actual == mm(mm(basis, mpow(shift, width)), inv_basis)
    counts["polynomial_actual_power_models"] += 1
    counts["polynomial_max_degree"] = max(counts["polynomial_max_degree"], degree)
    counts["polynomial_total_columns"] += size

    floor = zeros(d, d)
    for i in range(1, d):
        floor[i][i-1] = F(1)
    old_t = mm(mm(old, floor), inverse(old))
    f_old = poly_eval(old_t, coeffs)
    old_image = mm([r[:d] for r in actual[:d]], old)
    assert old_image == mm(f_old, old)
    counts["polynomial_old_head_columns"] += d

    for i in range(d):
        overflow = zeros(size, 1)
        for s, a_s in enumerate(coeffs):
            if i+s >= d:
                overflow = combine(overflow, h(0, i+s), a_s)
        got_full = mm(actual, h(0, i))
        expected_full = mm(f_old, col(old, i))+zeros(size-d, 1)
        expected_full = combine(expected_full, mscale(g1, unit(1, i)))
        expected_full = combine(expected_full, overflow)
        assert got_full == expected_full
        if i+degree >= d:
            assert got_full != combine(expected_full, overflow, -1)
            counts["polynomial_overflow_negative_control"] += 1

    g_last = g1*(2*L)**(rows-2)
    f_power = mpow(f_old, rows)
    last_start = (rows-1)*width
    returned = [r[last_start:last_start+d] for r in actual[:d]]
    expected_return = mscale(-1/g_last, mm(f_power, old))
    assert returned == expected_return
    assert all(not any(r[d:last_start]+r[last_start+d:]) for r in actual[:d])
    counts["polynomial_return_blocks"] += 1
    if norm(returned):
        counts["polynomial_nonzero_returns"] += 1
    for j in range(rows):
        for i in range(d, width):
            target = unit(j+1, i) if j+1 < rows else zeros(size, 1)
            assert col(actual, j*width+i) == target
            counts["polynomial_gap_columns"] += 1

    for j in range(1, rows):
        g_j = g1*(2*L)**(j-1)
        edge = h(j, d)
        for s, a_s in enumerate(coeffs):
            edge = combine(edge, h(j-1, d+s), -a_s)
        assert col(y, j*width+d-1) == mscale(1/g_j, edge)
        if degree:
            wrong = combine(edge, h(j-1, d+degree), coeffs[-1])
            wrong = combine(wrong, h(j-1, d+degree-1), -coeffs[-1])
            assert col(y, j*width+d-1) != mscale(1/g_j, wrong)
            counts["polynomial_wrong_shift_detected"] += 1
        counts["polynomial_step_edges"] += 1
        for i in range(d):
            got = mm(actual, unit(j, i))
            if j < rows-1:
                expected = mscale(2*L, unit(j+1, i))
            else:
                expected = zeros(size, 1)
                for s, a_s in enumerate(coeffs):
                    expected = combine(expected, h(j, i+s), -a_s/g_j)
            assert got == expected
            counts["polynomial_transfer_columns"] += 1


def check_lift(n):
    # The ideal model in (7), including different values on all colours and ends.
    B, d, period, lam = 2*n, 2*n+4, 2*n+8, 16
    nodes = [F(j, B+1) for j in range(1, B+1)]
    v = [[x**s for s in range(1, B+1)] for x in nodes]
    for ell in range(B, d):
        data = [F((-1)**i*(ell+i), i+1) for i in range(B)]
        coeffs = solve(v, data)
        p = {s*period+ell-s: c/lam**s for s, c in enumerate(coeffs, 1)}
        assert len(p) == B and min(p) >= period and max(p) < d*period
        for i, node in enumerate(nodes):
            terms = Counter()
            wrong = Counter()
            for deg, c in p.items():
                s, r = divmod(deg, period)
                terms[s+r] += c*(node*lam)**s
                wrong[r] += c*(node*lam)**s
            assert {e: c for e, c in terms.items() if c} == {ell: data[i]}
            assert wrong[ell] != data[i]
            counts["separated_targets"] += 1
            counts["unshifted_exponents_detected"] += 1


def check_split_weights():
    # Order the slots as (v,u), so the physical pair is (v,t*G*(u-v)).
    g = [[F(2), F(-1)], [F(1, 2), F(1)]]
    u = [[F(1), F(2)], [F(-1), F(1, 3)]]
    edge = mm(mm(g, u), inverse(g))
    zero = zeros(2, 2)
    hcat = lambda a, b: [x+y for x, y in zip(a, b, strict=True)]
    vcat = lambda a, b: a+b
    diag = lambda a, b: vcat(hcat(a, zeros(len(a), len(b[0]))),
                              hcat(zeros(len(b), len(a[0])), b))
    ident = eye(2)
    slot_diagonal = diag(u, u)
    old_embedding = vcat(ident, ident)
    old_physical = vcat(ident, zero)
    gap_embedding = vcat(zero, ident)
    for t, a in [(F(1, 7), F(1, 7)), (F(2), F(1)), (F(3), F(1)), (F(13), F(1))]:
        physical = vcat(hcat(ident, zero), hcat(mscale(-t, g), mscale(t, g)))
        raw_auxiliary = diag(g, mscale(a, g))
        change = mm(raw_auxiliary, inverse(physical))
        copied = mm(mm(physical, slot_diagonal), inverse(physical))
        assert copied == diag(u, edge)
        assert mm(mm(change, copied), inverse(change)) == diag(edge, edge)
        assert mm(physical, old_embedding) == old_physical
        expected_gap = vcat(zero, mscale(a/t, ident))
        assert mm(change, gap_embedding) == expected_gap
        counts["dual_weight_copies"] += 1
        if t != a:
            write = mm(physical, mscale(1/t**2, old_physical))
            assert write == vcat(mscale(1/t**2, ident), mscale(-1/t, g))
            assert write[2:] != mscale(-a/t**2, g)
            counts["wrong_write_weight_detected"] += 1


def check_geometric_duals():
    # Rows are tests on the physical (old, E_1,...,E_k) coordinates.
    # Each block has size two. L_l = span(1, 1/(l+2)) in parameter space.
    def hcat(blocks):
        return [sum(rows, []) for rows in zip(*blocks, strict=True)]

    shape = [[F(2), F(-1)], [F(1, 2), F(3)]]
    for k in range(1, 9):
        hs = [mm([[F(-1, l+2)], [F(1)]], [[F(1, l+1), F(l+1)]])
              for l in range(k)]
        total = zeros(2, 2)
        prefixes = []
        for h in hs:
            total = madd(total, h)
            prefixes.append(total)
        old = mm(total, inverse(shape))
        corr = hcat([combine(prefix, total, -1) for prefix in prefixes])
        scale = F(1, 2**k)/(1+norm(corr))
        extra = mscale(scale, corr)
        assert norm(extra) <= F(1, 2**k)
        extended = hcat([old, extra])
        assert [row[:2] for row in extended] == old
        for eta in (F(1, 2**19), F(1, 3), F(7, 2)):
            # Construct the primal relation (atomic (4)) independently.
            rel = zeros(2+2*k, 2*k)
            for r in range(2):
                for j in range(2):
                    rel[r][j] = scale*shape[r][j]
            for l in range(k):
                for j in range(2):
                    rel[2+2*l+j][2*l+j] = eta if l == k-1 else F(1)
                    if l:
                        rel[2+2*(l-1)+j][2*l+j] = F(-1)
            paired = mm(extended, rel)
            assert paired == mscale(scale, hcat(hs))
            for l in range(k):
                block = [row[2*l:2*l+2] for row in paired]
                assert mm([[F(1), F(1, l+2)]], block) == zeros(1, 2)
                counts["geometric_dual_pairs"] += 1
            counts["geometric_dual_models"] += 1
            if k > 1:
                wrong = mm(hcat([old, mscale(-1, extra)]), rel)
                assert mm([[F(1), F(1, 2)]], wrong)[0][:2] != [0, 0]
                counts["geometric_dual_wrong_sign_detected"] += 1


def check_diamond():
    # 0, three atoms, top. A closed subset of this finite model is a downset.
    le = lambda i, j: i == 0 or i == j or j == 4
    down = [mask for mask in range(32)
            if all(not (mask >> j & 1) or not le(i, j) or (mask >> i & 1)
                   for i in range(5) for j in range(5))]
    assert len(down) == 10
    counts["diamond_downsets"] = len(down)


if __name__ == "__main__":
    assert __debug__
    for d in (2, 3, 4, 5):
        for b in (F(3, 2), F(-11)):
            check_row(d, d+3, False, F(0), b, 0)
        for a, b in ((F(3, 4), F(-5, 4)), (F(2), F(0)), (F(0), F(1))):
            check_row(d, d+3, True, a, b, 7)
        check_lift(d-1)
    for d, coeffs, width in (
            (2, [F(0)], 5),
            (2, [F(1)], 9),
            (3, [F(-1, 2), F(2)], 7),
            (3, [F(1, 3), F(-2, 3), F(1)], 9),
            (4, [F(2), F(0), F(-1, 2), F(1, 4)], 11),
            (4, [F(0), F(0), F(0), F(1)], 16),
            (6, [F(-1), F(2), F(0), F(-3), F(0), F(5, 2)], 17)):
        check_polynomial_conversion(d, coeffs, width)
    check_diamond()
    check_split_weights()
    check_geometric_duals()
    info = dict(command=["python", "-B", "-X", "utf8", "operator-powers/check_orbit_join.py"],
                python=platform.python_version(), counts=dict(counts),
                sourceSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),
                scope="Exact rational affine and polynomial row models with short periods, "
                      "actual powers, ideal interpolation, split weights, geometric dual blocks and counting. No small-coupling "
                      "or limit proof.")
    lean = lean_record("OrbitJoin", "Closed sets and inverse maps under explicit compactness, "
                       "approximation, closed graph, generator and orbit hypotheses; "
                       "finite cover from separation and rank drop on intersections.")
    for kind, record in [("checks", info), ("lean", lean)]:
        (HERE / f"orbit-join-{kind}.json").write_text(
            json.dumps(record, ensure_ascii=False, indent=2)+"\n", encoding="utf8")
    print(counts)
