"""Finite diagnostics for the labelled graph and square-zero norm formula."""
import hashlib
import json
from pathlib import Path

import numpy as np


rng = np.random.default_rng(140126)


def random_matrix(rows, cols):
    return rng.normal(size=(rows, cols)) + 1j * rng.normal(size=(rows, cols))


def norm(a):
    return np.linalg.norm(a, ord=2)


def graph(d, b, delta):
    r = 3*d + 4
    ident = np.eye(b)
    n = np.zeros((r*b, r*b), dtype=complex)
    blocks = n.reshape(r, b, r, b)

    def edge(i, j, weight, label=ident):
        assert not blocks[i, :, j, :].any()
        blocks[i, :, j, :] = weight*label

    edge(0, 1, 1)
    for j in range(d+1):
        a = 3*j
        edge(a+1, a+2, delta)
        edge(a+3, a+2, delta)
        if j:
            edge(a, a+1, delta)
            edge(a+3, a+1, delta, np.linalg.qr(random_matrix(b, b))[0])

    n2 = n@n
    assert not (n2@n).any()
    # Compare each compressed coefficient of I, n and n^2 separately.
    for j, scale in ((1, 1), (2, delta)):
        ii = np.r_[j*b:(j+1)*b, 0:b]
        for k, power in enumerate((np.eye(r*b), n, n2)):
            expected = np.eye(2*b) if not k else np.zeros((2*b, 2*b))
            if k == j:
                expected[b:, :b] = scale*ident
            assert np.array_equal(power[np.ix_(ii, ii)], expected)

    vals, vecs = np.linalg.eigh(n.conj().T@n)
    assert vals[-b-1] <= 6*delta**2 + 1e-12
    assert np.max(abs(vals[-b:]-1)) < 1e-12
    p = vecs[:, -b:]@vecs[:, -b:].conj().T
    expected = np.zeros_like(p)
    expected[b:2*b, b:2*b] = ident
    assert norm(p-expected) < 1e-11

    # Use the actual graph, without specifying the claimed order of propagation.
    adj = np.any(blocks != 0, axis=(1, 3))
    known = {1}
    while len(known) < r:
        old = known.copy()
        for v in old:
            for col in (adj[:, v], adj[v, :]):
                unknown = set(np.flatnonzero(col)) - known
                if len(unknown) == 1:
                    known.update(unknown)
        assert known != old
    return r


def square(m, n, h):
    b = random_matrix(m, n)
    z = np.zeros((m+n, m+n), dtype=complex)
    z[:m, m:] = b
    a0, a1 = random_matrix(h, h), random_matrix(h, h)
    lhs = norm(np.kron(a0, np.eye(m+n)) + np.kron(a1, z))
    rhs = norm(np.block([[a0, norm(b)*a1], [np.zeros_like(a0), a0]]))
    assert abs(lhs-rhs) < 1e-11*rhs


if __name__ == "__main__":
    sizes = [graph(d, b, delta) for d in range(7) for b in (1, 2, 4)
             for delta in (1/8, 1/4, 0.333)]
    shapes = [(m, n, h) for m in range(1, 6) for n in range(1, 6)
              for h in (1, 2, 3, 5)]
    for shape in shapes:
        square(*shape)
    report = {
        "command": ["python", "operator-powers/check_cubic_rigidity.py"],
        "sourceSHA256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "numpy": np.__version__, "seed": 140126,
        "graphs": len(sizes), "verticesLocated": sum(sizes),
        "coefficientCompressions": 6*len(sizes), "squareZeroCases": len(shapes),
        "scope": "Finite matrices only. No verification of the infinite-dimensional lifting obstruction or common compact similarity."
    }
    print(json.dumps(report, indent=2))
