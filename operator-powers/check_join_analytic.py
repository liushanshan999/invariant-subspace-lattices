"""Exact isolated tests for analytic lifts on independent nilpotent color chains."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from math import ceil, gcd
from pathlib import Path
import platform
import sys

from check_distributive import inverse

HERE = Path(__file__).resolve().parent
counts = Counter()
EPS = F(1, 2**10)


def jet(kind, A, length):
    if kind == 'polynomial':
        return ([1, -1, 0, 1, -1] + [0]*length)[:length]
    assert kind == 'geometric'
    return [(-A)**k for k in range(length)]  # 1/(1+Az), radius 1/A


def recurrence(phi, a, length):
    # phi (phi^a)' = a phi' phi^a; integer coefficients in these examples.
    out = [1]
    for k in range(1, length):
        value = sum(((a+1)*j-k)*phi[j]*out[k-j] for j in range(1, k+1))
        x, rem = divmod(value, k)
        assert not rem
        out.append(x)
    return out


def direct_powers(phi, wanted, length):
    """Independent multiplication modulo z^length, with no derivative identities."""
    v = [1] + [0]*(length-1)
    out = {}
    for a in range(1, max(wanted)+1):
        v = [sum(phi[j]*v[k-j] for j in range(k+1)) for k in range(length)]
        if a in wanted:
            out[a] = v
    return out


def interpolate(d, B, h, nodes, target, phi):
    # Endpoints are labeled by color and slot; there is no color multiplier.
    state = [[F()]*(d-B) for _ in nodes]
    leading_only = [[F()]*(d-B) for _ in nodes]
    q = {}
    matrices = {}
    for e in range(B, d):
        r0 = (e-1) % h + 1
        powers = [r0+h*s for s in range(len(nodes))]
        if r0 not in matrices:
            matrices[r0] = inverse([[u**r for r in powers] for u in nodes])
        rhs = [row[e-B]-got[e-B] for row, got in zip(target, state, strict=True)]
        for r, row in zip(powers, matrices[r0], strict=True):
            a, rem = divmod(e+(d-1)*r, h)
            assert rem == 0 and 0 < r <= B <= e and a not in q
            weight = sum(x*y for x, y in zip(row, rhs, strict=True))
            q[a] = weight / EPS**r
            series = recurrence(phi, a, d-e)
            for j, u in enumerate(nodes):
                base = weight*u**r
                leading_only[j][e-B] += base
                for k, c in enumerate(series):
                    state[j][e-B+k] += base*c
    assert state == target
    assert any(a[1] != b[1] for a, b in zip(leading_only, target, strict=True))
    counts['ignoring_higher_terms_detected'] += 1
    counts['distinct_exponents'] += len(q)
    return q


def endpoint_test(d, B, h, nodes, target, phi, q, next_B):
    # Reconstruct from q alone. For W^(h*a), divide by d to count complete
    # blocks W^d = eps*y. Substitute W -> t and y -> u*t only afterwards.
    direct = direct_powers(phi, q, d-B)
    for i, u in enumerate(nodes):
        output = [F()]*d
        for a, coeff in q.items():
            assert next_B <= h*a < d*d
            blocks, tail = divmod(h*a, d)
            degree = blocks + tail
            assert blocks >= 1 and B <= degree < d
            v = coeff*(EPS*u)**blocks
            for k, c in enumerate(direct[a][:d-degree]):
                output[degree+k] += v*c
        assert output == [0]*B + target[i]
        counts['endpoint_coefficients'] += d-B
        counts['forced_low_zeros'] += B
    counts['cases'] += 1


def bridge_test(A, d, h, kind, q):
    # Z = two d-chains of constant weight 1/2. Y joins them by one link rho.
    # For a polynomial g, g(Y)-g(Z) has entries only along paths crossing
    # the bridge. At length j there are min(j,2d-j) distinct such paths.
    M = 2*sum(A**j for j in range(d))
    C = sum(j*A**j for j in range(1, d)) + d*A**d*M
    T = sum(a*abs(v)*M**(a-1) for a, v in q.items())
    rho = F(1, max(2*d*A**d, ceil(2**A * (1+T)*C)))
    assert d*A**d*rho <= F(1, 2) and T*C*rho <= F(1, 2**A)
    # Multiplication in Q[z]/(z^(2d)) is exact at Z and Y, even for the
    # geometric series. No endpoint substitution or eps simplification here.
    phi = jet(kind, A, 2*d)
    f = [0]*h + phi[:2*d-h]
    g = [F()]*(2*d)
    small = {a for a in q if a*h < 2*d}
    for a, jet_a in direct_powers(phi, small, 2*d).items():
        for j in range(a*h, 2*d):
            g[j] += q[a]*jet_a[j-a*h]
    assert not any(g[:d]) and any(g[d:])
    def frob_sq_over_rho_sq(coefs):
        return sum(min(j, 2*d-j)*F(coefs[j])**2 / 4**(j-1)
                   for j in range(1, 2*d))
    f_sq = frob_sq_over_rho_sq(f)
    g_sq = frob_sq_over_rho_sq(g)
    assert 0 < f_sq <= C*C and 0 < g_sq <= (T*C)**2
    counts['two_chain_bridges'] += 1
    counts['bridge_frobenius_bounds'] += 2
    return dict(rhoDenominatorBits=rho.denominator.bit_length(),
                firstNonzeroDegree=next(j for j, v in enumerate(g) if v))


def case(n, d, h, kind):
    A = n+1
    p = 1+n//2
    B = 2*p*A
    next_B = 2*(1+(n+1)//2)*(n+2)
    assert 1 <= h <= A and all(d % j == 0 for j in range(1, A+1))
    assert d > next_B+1 and d > B+1
    nodes = [F(1, j) for j in range(1, 2*p+1)]
    assert len({u**h for u in nodes}) == 2*p
    target = [[F((-1)**(i+j)*(i+j+1), j+1) for j in range(d-B)] for i in range(2*p)]
    phi = jet(kind, A, d-B)
    assert phi[0] == 1 and all(abs(c) <= A**j for j, c in enumerate(phi))
    q = interpolate(d, B, h, nodes, target, phi)
    endpoint_test(d, B, h, nodes, target, phi, q, next_B)
    record = dict(n=n, d=d, p=p, h=h, B=B, nextB=next_B, phi=kind,
                  endpointCoefficients=2*p*(d-B), minOrder=h*min(q), maxOrder=h*max(q))
    if n <= 2:
        record['bridge'] = bridge_test(A, d, h, kind, q)
    return record


def controls():
    # A collision can also occur for distinct complex nodes whose h-powers
    # coincide. Use e divisible by h so the two leading rows agree exactly.
    for u, v in [(1, 1), (1, -1)]:
        assert [u**r for r in (2, 4)] == [v**r for r in (2, 4)]
        counts['node_collisions'] += 1
    h, d, e = 2, 13, 5
    residues = [(e+(d-1)*r) % h for r in range(h)]
    assert 0 not in residues and e % gcd(h, d-1)
    # h not dividing d alone does not always imply failure.
    assert 14 % 3 and (5+(14-1)*1) % 3 == 0
    counts['unsolvable_congruence'] += 1
    return dict(collisions='p=1, h=2, e=B=4. Endpoints (1,1) or (1,-1) give '
                'identical rows [1,1] at r=2,4 but targets +1,-2.',
                congruence=dict(h=h, d=d, e=e, residuesModH=residues,
                    reason='gcd(h,d-1) does not divide e. Not every h failing to divide d '
                           'creates an obstruction: h=3,d=14,e=5 admits r=1.'))


def main():
    if not __debug__:
        raise RuntimeError('Run without -O.')
    samples = [case(n, d, h, kind)
               for n, d in enumerate((8, 14, 18, 36, 60))
               for h in range(1, n+2) for kind in ('polynomial', 'geometric')]
    counterexamples = controls()
    report = dict(
        command=["python", "-B", "-X", "utf8", "operator-powers/check_join_analytic.py"], python=platform.python_version(),
        sourceSHA256=sha256(Path(__file__).read_bytes()).hexdigest(),
        dependencies={'check_distributive.py': sha256(
            (HERE/'check_distributive.py').read_bytes()).hexdigest()},
        counts=dict(counts), examples=samples, controls=counterexamples,
        parameters='A=n+1; eps=1/1024; u_j=1/j. Polynomial phi=1-z+z^3-z^4; '
                   'geometric phi=1/(1+A*z), radius 1/A.',
        bridge='Two half-weight d-chains; join weight rho=1/max(2*d*A^d, '
               'ceil(2^A*(1+T)*C)). Exact Frobenius bounds for f and q after f. '
               'The bridge uses a separate simple nilpotent model with the same q.',
        scope='Exact finite endpoint jets via recurrence and independent truncated '
              'multiplication. The dimensions describe isolated layers, not a tower. '
              'No verification of simultaneous approximation for all analytic germs, '
              'operator limits, or the invariant lattice.')
    (HERE/'join-analytic-checks.json').write_text(
        json.dumps(report, indent=2, ensure_ascii=False)+'\n', encoding='utf8')
    print(dict(counts))


if __name__ == '__main__':
    main()
