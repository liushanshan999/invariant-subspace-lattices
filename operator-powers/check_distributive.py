"""Shared rational matrix and finite order routines."""
from fractions import Fraction as F


def zeros(n, m):
    return [[F(0) for _ in range(m)] for _ in range(n)]


def eye(n):
    a = zeros(n, n)
    for i in range(n):
        a[i][i] = F(1)
    return a


def mm(a, b):
    # Exploit the many zero entries of the test matrices.
    out = zeros(len(a), len(b[0]))
    nz = [[(j, y) for j, y in enumerate(row) if y] for row in b]
    for i, row in enumerate(a):
        for r, x in enumerate(row):
            if x:
                for j, y in nz[r]:
                    out[i][j] += x*y
    return out


def madd(a, b):
    return [[x+y for x, y in zip(ra, rb, strict=True)]
            for ra, rb in zip(a, b, strict=True)]


def mscale(c, a):
    return [[c*x for x in row] for row in a]


def mpow(a, n):
    z = eye(len(a))
    while n:
        if n & 1:
            z = mm(z, a)
        a = mm(a, a)
        n //= 2
    return z


def inverse(a):
    n = len(a)
    aug = [list(row)+list(e) for row, e in zip(a, eye(n), strict=True)]
    for j in range(n):
        p = next(i for i in range(j, n) if aug[i][j])
        aug[j], aug[p] = aug[p], aug[j]
        q = aug[j][j]
        aug[j] = [x/q for x in aug[j]]
        for i in range(n):
            if i != j and aug[i][j]:
                q = aug[i][j]
                aug[i] = [x-q*y for x, y in zip(aug[i], aug[j], strict=True)]
    return [row[n:] for row in aug]


def solve(a, b):
    n = len(a)
    aug = [list(row)+[rhs] for row, rhs in zip(a, b, strict=True)]
    for j in range(n):
        p = next(i for i in range(j, n) if aug[i][j])
        aug[j], aug[p] = aug[p], aug[j]
        q = aug[j][j]
        aug[j] = [x/q for x in aug[j]]
        for i in range(n):
            if i != j and aug[i][j]:
                q = aug[i][j]
                aug[i] = [x-q*y for x, y in zip(aug[i], aug[j], strict=True)]
    return [row[-1] for row in aug]


def posets(n):
    edges = [(i, j) for i in range(n) for j in range(i+1, n)]
    for mask in range(1 << len(edges)):
        rel = {edge for q, edge in enumerate(edges) if mask >> q & 1}
        if any((i, k) in rel and (k, j) in rel and (i, j) not in rel
               for i, j in edges for k in range(i+1, j)):
            continue
        yield rel


def block_diag(blocks):
    size = sum(len(b) for b in blocks)
    out = zeros(size, size)
    off = 0
    for block in blocks:
        for i, row in enumerate(block):
            out[off+i][off:off+len(block)] = row[:]
        off += len(block)
    return out
