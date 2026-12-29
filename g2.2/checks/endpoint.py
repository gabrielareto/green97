"""Audit Section 5 with exact integers and fractions. Square all ratios.
The displayed positive square roots are rounded, no floating-point assertion.
"""
from fractions import Fraction as Q
from math import comb, factorial as fac, sqrt
from itertools import permutations
from functools import lru_cache


def det(a):
    rows = [list(map(Q, line)) for line in a]
    n = len(rows)
    ans = Q(1)
    for j in range(n):
        k = next((k for k in range(j, n) if rows[k][j]), None)
        if k is None:
            return Q(0)
        if k != j:
            rows[j], rows[k] = rows[k], rows[j]
            ans = -ans
        pivot = rows[j][j]
        ans *= pivot
        for i in range(j+1, n):
            t = rows[i][j]/pivot
            if t:
                for h in range(j+1, n):
                    rows[i][h] -= t*rows[j][h]
    return ans


def exact(A):
    n = len(A)
    full = (1 << n) - 1
    allowed = [sum(a << j for j, a in enumerate(row)) for row in A]

    @lru_cache(None)
    def extend(remaining):
        if not remaining:
            return 1
        i = n - remaining.bit_count()
        moves = remaining & allowed[i]
        total = 0
        while moves:
            bit = moves & -moves
            total += extend(remaining ^ bit)
            moves ^= bit
        return total

    answer = extend(full)
    if n <= 9:
        assert answer == sum(all(A[i][j] for i, j in enumerate(p)) for p in permutations(range(n)))
    return answer


def formula(name, r):
    # Return size, degree, count and the unshifted centred determinant.
    if name == 'holes':
        return (3*r, 2*r, fac(r)**3 * sum(comb(r,k)**3 for k in range(r+1)), Q(9,16))
    if name == 'bridge':
        count = sum((fac(r)//fac(k))**2 for k in range(r+1))
        gap = (1-Q(r-1,r+1)**2) * (1-Q(1,r+1)**2)**(2*r-2)
        return 2*r, r+1, count, gap
    assert name == 'bits'
    return 4*r, 2*r, fac(2*r)**2, Q(0)


def edge(name, r, i, j):
    if name == 'holes':
        return i//r != j//r
    if name == 'bridge':
        return i//r == j//r or i%r == j%r
    return (i//r)%2 == j//(2*r)


def verify(name, r):
    m, deg, count, D = formula(name, r)
    I = range(m)
    A = [[int(edge(name,r,i,j)) for j in I] for i in I]
    assert set(map(sum, A)) == set(map(sum, zip(*A))) == {deg}
    assert exact(A) == count
    P = [[Q(a, deg) for a in row] for row in A]
    B = [[p-Q(1,m) for p in row] for row in P]
    if name == 'bits':
        assert all(not sum(B[i][k]*B[k][j] for k in I) for i in I for j in I)
    D0 = det([[int(i == j)-sum(B[k][i]*B[k][j] for k in I) for j in I] for i in I])
    # Build the shifted Hessian directly from edge incidences, not via a Schur formula.
    s = [1]*m + [-1]*m
    H = [[Q(x*y,2*m) for y in s] for x in s]
    for i in I:
        for j in I:
            if A[i][j]:
                for a in (i, j+m):
                    for b in (i, j+m):
                        H[a][b] += P[i][j]
    assert D0 == D and det(H) == 2*D
    print(name, r, 'm', m, 'N', count, 'det', D)


def ratio2(name, r):
    m, deg, N, D = formula(name, r)
    assert D > 0
    return Q(N*m**m, fac(m)*deg**m)**2 * D


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    cases = [('holes',5), ('bridge',8), ('bits',4)]
    for name, end in cases:
        for r in range(1, end+1):
            verify(name,r)
    print('Exact count plus two determinants:', sum(b for _, b in cases), 'boards')
    print('r      holes N/F       bridge N/F')
    for r in (2, 4, 10, 30, 100, 300, 1000):
        print(f'{r:4d}', *(f'{sqrt(ratio2(a,r)):.10f}' for a in ('holes','bridge')))
    assert Q(999,1000)**2 < ratio2('holes',1000) < Q(1001,1000)**2
    assert ratio2('bridge',1000) > Q(109,100)**2
    print('PASS')
