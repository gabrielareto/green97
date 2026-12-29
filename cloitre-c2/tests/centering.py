"""C2. Rational adversarial tests of the one-step algebra, using SymPy.
All entries and traces here are evaluated exactly.
These finite tests give no asymptotic remainder estimate.
"""
from itertools import permutations
from math import prod
import sympy as sp

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")
Q = sp.Rational


def labels(i, j):
    return (0, i), (1, j), (2, i-j), (3, i+j)


def pair_blocks():
    # Disjoint 2x2 tiles. Equal nonzero row and column separations can
    # occur only at distance 1, so precisely two opposite corners collide.
    rows = (0, 1, 16, 17, 32, 33)
    cols = (0, 1, 4, 5, 8, 9)
    P = {(x, y): Q(1, 4) for x in rows for y in cols if x//16 != y//4}
    return P


def private(m, hole=True):
    # All diagonals private, one possible hole in the upper left corner.
    # Every child after any deletion has, up to relabelling, the same form.
    def weight(i, j):
        if not hole:
            return Q(1, m)
        if i*j == 0:
            return Q(1, m-1)
        return Q(m-2, (m-1)**2)
    return {(i*(m+1), j): weight(i, j) for i in range(m) for j in range(m)
            if not (hole and i == j == 0)}


def circulant(m):
    # All available cells have private diagonals. Two missing cyclic offsets.
    return {(i*(m+1), j): Q(1, m-2) for i in range(m) for j in range(m)
            if (j-i) % m not in (0, 1)}


def irregular():
    # Exact feasible masses on an ordinary board with a 2 by 2 perturbation.
    # Only incidence algebra is tested here, no log-linear factorization.
    a = [1, -1, 0, -1, 1]
    P = {(i, j): Q(16-x*y, 80) for i, x in enumerate(a) for j, y in enumerate(a)}
    for i, j in [(0, 1), (3, 4), (0, 4), (3, 1)]:
        P[i, j] += Q(1 if i+j in (1, 7) else -1, 125)
    return P


def data(P, extra=0, factor=True):
    m = len(set(x for x, y in P))
    assert m == len(set(y for x, y in P))
    names = sorted({z for pos in P for z in labels(*pos)})
    names.extend((2, 100000+i) for i in range(extra))
    n, k = len(names), len(P)
    edges = [tuple(names.index(z) for z in labels(*pos)) for pos in P]
    R = sp.zeros(n, k)
    for b, edge in enumerate(edges):
        for i in edge:
            R[i, b] = 1
    p = sp.Matrix(list(P.values()))
    s = sp.ones(n, 1)-R*p
    assert list(s[:2*m, 0]) == [0]*(2*m) and min(s[2*m:, 0]) > 0
    M = sp.diag(*s)+R*sp.diag(*p)*R.T
    g = sp.Matrix([1]*m+[-1]*m+[0]*(n-2*m))
    E = g*g.T/(2*m)
    Z = None
    if factor:
        # Recover log-linear factors without assuming their values.
        z = {i: s[i] for i in range(2*m, n)}
        z[0] = Q(1)
        for _ in range(m):
            for b, e in enumerate(edges):
                missing = [i for i in e if i not in z]
                if len(missing) == 1:
                    z[missing[0]] = p[b]/prod(z.get(i, 1) for i in e)
        assert len(z) == n
        assert all(prod(z[i] for i in e) == p[b] for b, e in enumerate(edges))
        Z = prod(z.values())
    return m, edges, R, p, M, E, Z


def test(name, P, extra=0, factor=True):
    m, edges, R, p, M, E, _ = data(P, extra, factor)
    n = M.rows
    H = (M+E).inv(method='DM')
    J = M-sp.eye(n)
    C = J*(H-E)*J
    assert C == H-sp.eye(n)+J+E
    HJ = H*J
    assert all(HJ[i, i] == -C[i, i] for i in range(n))
    A = R.T*H*R
    assert A*p == sp.ones(len(p), 1)
    hits = R.T*R
    t = [sum(H[i, j] for i, j in permutations(b, 2)) for b in edges]
    beta = [3*p[b]+t[b]/2 for b in range(len(p))]
    proxy, uncorrected = [], []
    for e, dead in enumerate(edges):
        # Build the linearized surviving perturbation and true loss pattern
        # directly from surviving labels. Distinguish the self-hit e=b.
        linear = sp.zeros(n)
        lost = sp.zeros(n)
        coeff = sp.zeros(n)
        for b, cell in enumerate(edges):
            h, q = hits[b, e], hits[b, e]-A[b, e]
            assert h == (4 if b == e else len(set(dead).intersection(cell)))
            assert b == e or h in (0, 1)
            for i, j in permutations(cell, 2):
                if not h:
                    linear[i, j] = p[b]*q
                elif i not in dead and j not in dead:
                    lost[i, j] = p[b]
                coeff[i, j] = p[b]*(R[i, e]+R[j, e]-A[b, e])
                diff = coeff[i, j]-linear[i, j]+lost[i, j]
                assert diff == (p[b]*(q-2*int(b == e)) if h else 0)
        lost_trace = sum(x*x for x in lost.todok().values())
        assert lost_trace == 6*sum(p[b]**2*hits[b, e] for b in range(len(p)))-24*p[e]**2
        dc = sum(C[i, i] for i in dead)
        re = R[:, e]
        t0 = 3*p[e]-Q(1, 2*m)-(re.T*C*re)[0]/2
        contraction = sum(H[j, i]*v for (i, j), v in coeff.todok().items())
        g0 = dc+contraction-3*sum(p[b]**2*hits[b, e] for b in range(len(p)))
        s0 = sum(p[b]**2*(hits[b, e]-2*A[b, e]) for b in range(len(p)))
        assert contraction == -2*dc-sum(p[b]*t[b]*A[b, e] for b in range(len(p)))
        assert (re.T*C*re)[0]-dc == t[e]+12*p[e]-Q(1, m)
        actual = t0-g0/2-3*s0/2
        centered = sum(p[b]*beta[b]*A[b, e] for b in range(len(p)))-beta[e]
        assert actual == centered
        proxy.append(actual)
        uncorrected.append(t0-g0/2)
    assert p.dot(sp.Matrix(proxy)) == 0
    assert p.dot(sp.Matrix(uncorrected)) != 0
    print(name, 'm', m, 'labels', n, 'choices', len(p), 'nonzero',
          sum(x != 0 for x in proxy), 'weighted mean 0, uncorrected nonzero')
    return proxy


def determinant_test():
    # Two distinct child types. Compute the child by dropping isolates,
    # then compare to both principal-minor formulas with isolates retained.
    P = private(5)
    m, edges, R, p, M, E, _ = data(P)
    B = M+E
    H = B.inv(method='DM')
    G = B.det(method='domain-ge')
    for pos in [(0, 1), (6, 1)]:
        row, col = pos
        dead = edges[list(P).index(pos)]
        keep = [i for i in range(M.rows) if i not in dead]
        hole = row*col != 0
        child = private(m-1, hole)
        _, _, _, _, M0, E0, _ = data(child)
        ratio = (M0+E0).det(method='domain-ge')/G
        # Construct J' directly from the child weights indexed on parent labels.
        J1 = sp.zeros(len(keep))
        for (x, y), b in zip(P, edges):
            if x == row or y == col:
                continue
            assert not set(b).intersection(dead)
            mass = child[(0 if x == 0 else m, 0 if y == 0 else 1)]
            for i, j in permutations(b, 2):
                J1[keep.index(i), keep.index(j)] = mass
        A = J1+sp.eye(len(keep))-M.extract(keep, keep)
        V = B.extract(keep, keep).inv(method='DM')
        corr = 1-Q(1, m)
        small = H.extract(dead, dead).det()*(sp.eye(len(keep))+V*A).det(method='domain-ge')
        assert ratio*corr == small
        full = sp.zeros(B.rows)
        for (i, j), x in A.todok().items():
            full[keep[i], keep[j]] = x
        star = (B+full).inv(method='DM')
        large = star.extract(dead, dead).det()*(sp.eye(B.rows)+H*full).det(method='domain-ge')
        assert ratio*corr == large
        assert ratio != large
    print('Both determinant factorizations exact in both child types, shift omission detected')


if __name__ == '__main__':
    first = test('shared tiles', pair_blocks())
    uneven = test('one hole', private(5))
    assert any(test('cyclic holes', circulant(5)))
    assert uneven == test('one hole + isolated', private(5), 71)
    assert any(test('ordinary nonfactorized', irregular(), factor=False))
    determinant_test()
