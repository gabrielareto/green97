"""Reproduce the even-order parity-colour check with Python 3 and NumPy.

Run python parity.py.
Rows and columns are indexed from 0. A solution is a permutation whose
colours (i mod 2, (i + j) mod n) are all distinct. Symmetries are retained.
The finite counts test the prediction without proving its limiting ratio.
"""

from itertools import combinations, permutations
from math import e, exp, factorial, isclose, sqrt

import numpy as np


def brute(n):
    """Direct enumeration, independent of the decomposition below."""
    return sum(
        len({(i % 2, (i + j) % n) for i, j in enumerate(perm)}) == n
        for perm in permutations(range(n))
    )


def half_table(h):
    """A[X,Y] counts bijections k -> l from X to Y with distinct k+l mod h."""
    size = 1 << h
    table = np.zeros((size, size), dtype=np.int64)

    def extend(x, next_row, counts):
        # counts[(y, s)] records used columns and sums for row subset x.
        for (y, _), ways in counts.items():
            table[x, y] += ways
        # Adding rows in increasing order visits every subset exactly once.
        for k in range(next_row, h):
            child = {}
            for (y, s), ways in counts.items():
                for col in range(h):
                    cbit = 1 << col
                    sbit = 1 << ((k + col) % h)
                    if y & cbit or s & sbit:
                        continue
                    key = (y | cbit, s | sbit)
                    child[key] = child.get(key, 0) + ways
            extend(x | (1 << k), k + 1, child)

    extend(0, 0, {(0, 0): 1})
    return table


def count(n):
    """Combine the two row parities via complementary column sets."""
    assert n % 2 == 0 and 4 <= n <= 16  # All counts and sums fit in int64.
    # Write i=2k+r and j=2l+t. Within fixed r, the two values of t
    # give disjoint symbol parities. Within fixed (r,t), collisions
    # are precisely repetitions of k+l modulo h=n/2.
    a = half_table(n // 2)
    # For one row parity, choose rows X going to even columns Y.
    # The other rows go to odd columns Z. Reversing the array axis
    # replaces index X by (2**h - 1) - X, its bitwise complement in h bits.
    # b[Y,Z] = sum_X a[X,Y] a[complement(X),Z].
    b = a.T @ a[::-1, :]
    # The other row parity must use the complementary columns in both groups.
    return int(np.sum(b * b[::-1, ::-1]))


def determinant(n, group=None):
    """Build the full incidence matrix, then remove the gauge by a rank-one term."""
    if group is None:
        group = np.arange(n) % 2
    incidence = np.zeros((4 * n, n * n))
    for i in range(n):
        for j in range(n):
            colour = group[i] * n + (i + j) % n
            incidence[[i, n + j, 2 * n + colour], n * i + j] = 1
    slack = np.repeat([0.0, 0.5], 2 * n)
    p = np.full(n * n, 1.0 / n)
    assert np.allclose(incidence @ p + slack, 1.0, rtol=0, atol=1e-13)
    matrix = np.diag(slack) + (incidence * p) @ incidence.T
    g = np.repeat([1.0, -1.0, 0.0, 0.0], n) / sqrt(2 * n)
    assert np.linalg.norm(matrix @ g) < 1e-13
    value = np.linalg.det(matrix + np.outer(g, g))
    return value


def check_splits():
    """Compare the full shifted determinant with the Fourier product in §9.2."""
    tested = 0
    for n in range(4, 13, 2):
        for rows in combinations(range(n), n // 2):
            group = np.zeros(n, dtype=int)
            group[list(rows)] = 1
            hat = np.fft.fft(2 * group - 1) / n
            product = 0.5 * np.prod(1.0 - 0.5 * np.abs(hat[1:])**2)
            assert isclose(determinant(n, group), product, rel_tol=1e-12)
            if np.array_equal(group, (np.arange(n) // 2) % 2):
                assert isclose(product, 9.0 / 32.0, rel_tol=1e-12)
            tested += 1
    assert tested == 1272
    print(f"Fourier product and full shifted determinant agree for {tested} balanced sign patterns (even n from 4 to 12).")


def main():
    check_splits()
    print("Colour (i mod 2, (i+j) mod n), even n, zero-based indices.")
    print("T = n! (2/e)^n, F0 = T sqrt(2/det*), F = F0 exp(-1/2).")
    print(f"Predicted F/T = sqrt(8/e) = {sqrt(8/e):.12f}.")
    print("Q is the exact DP count. A dash means brute force was skipped.")
    print(f"{'n':>2} {'Q':>16} {'brute':>7} {'det*':>12} {'Q/T':>14} {'Q/F':>14} {'Q/F0':>14}")
    for n in range(4, 17, 2):
        q = count(n)
        direct = brute(n) if n <= 8 else "-"
        if n <= 8:
            assert direct == q
        det = determinant(n)
        assert isclose(det, 0.25, rel_tol=1e-12)
        t = factorial(n) * (2 / e) ** n
        f0 = t * sqrt(2 / det)
        f = f0 * exp(-0.5)
        print(f"{n:2d} {q:16d} {direct:>7} {det:12.10f} {q/t:14.10f} {q/f:14.10f} {q/f0:14.10f}")


if __name__ == "__main__":
    main()
