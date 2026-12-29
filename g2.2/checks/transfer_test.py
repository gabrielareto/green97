"""Exact finite exercise of the two-law identity. Python 3.10+.

This uses the deliberately crude F(S)=m! on a residual m by m board.
The good prefixes leave a full two by two square with four distinct
colours. No claim is made about the asymptotic or regularity.
"""
from fractions import Fraction as F
from collections import Counter
from itertools import permutations, combinations
from math import comb, factorial

if not __debug__:
    raise SystemExit("Run Python without optimization so assertions execute.")


def trial(n):
    def colour(i, j):
        return i % 2, (i+j) % n

    # Count ordered deletion paths by their sequence of branching numbers.
    # Uniform choice is proportional to the constant child prediction (m-1)!.
    # Each edge kills all cells sharing a row, column or colour, including itself.
    hist = Counter()
    leaves = Counter()

    def walk(live, m, degrees):
        if m == 2:
            good = len(live) == 4 and len({c for i,j,c in live}) == 4
            if good:
                hist[degrees] += 1
            leaves[good] += 1
            return
        if not live:
            leaves[False] += 1
            return
        for i,j,c in live:
            residual = tuple((r,s,t) for r,s,t in live if i != r and j != s and c != t)
            walk(residual, m-1, degrees+(len(live),))

    walk(tuple((i,j,colour(i,j)) for i in range(n) for j in range(n)), n, ())
    pa = weighted = F(0)
    for degrees, times in hist.items():
        prob = prod_z = F(1)
        for m, num in zip(range(n, 2, -1), degrees):
            prob /= num
            prod_z *= F(num, m*m)
        # N(S_2)/F(S_2) is one on this event.
        assert prob*prod_z == F(4, factorial(n)**2)
        pa += times*prob
        weighted += times*prob*prod_z

    # Count good prefixes from complete solutions instead, without deletion.
    # For every retained pair of rows both ways of filling their columns
    # are legal precisely when all four colours are available and distinct.
    q = success = 0
    for p in permutations(range(n)):
        labels = [colour(i,j) for i,j in enumerate(p)]
        if len(set(labels)) != n:
            continue
        q += 1
        for i,j in combinations(range(n), 2):
            c,d = colour(i,p[j]),colour(j,p[i])
            success += c != d and c not in labels and d not in labels
    pu = F(success, q*comb(n,2))
    assert 0 < pu < 1 and 0 < pa < 1
    assert 2*leaves[True] == success*factorial(n-2)
    assert weighted == F(q,factorial(n))*pu
    assert weighted != pa and pu != pa
    assert weighted != F(q,factorial(n))
    print("n",n,"Q",q,"good ordered prefixes",leaves[True],"branch patterns",len(hist))
    print("P_A",pa,"P_U",pu,"weighted",weighted,"Q/F",F(q,factorial(n)))


if __name__ == "__main__":
    for side in (4,6):
        trial(side)
