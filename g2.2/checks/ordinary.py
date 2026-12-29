"""Ordinary queens. Exact integers. Python 3.10+ without -O.

Reimplementation of the mask weights and ranges in kent234535's OMA.answer
at lefttosolve2/open-math-agents 3af074a, lines 17–23 and 125–130.
No imported result or source code. Direct permutation test uses distances.
Bit recursion selects one unused column in each row, deleting attacked columns.
"""
from itertools import combinations, permutations
from math import comb, prod


def masks(n, m):
    for bits in range(1 << m):
        size = bits.bit_count()
        if size <= n:
            yield bits, (-1)**(n-size) * comb(m-size, n-size)


def sieve(n):
    columns = list(masks(n, n))
    # j-i+n and j+i index [−n,n) and [0,2n) respectively.
    diffs = [([b >> (n-i) for i in range(n)], w) for b, w in masks(n, 2*n)]
    sums = [([c >> i for i in range(n)], w) for c, w in masks(n, 2*n)]
    count = 0
    for b, wb in diffs:
        for c, wc in sums:
            rows = [x & y for x, y in zip(b, c)]
            count += wb * wc * sum(wa * prod((row & a).bit_count() for row in rows)
                                   for a, wa in columns)
    return count


def search(n):
    full = (1 << n) - 1

    def extend(used, falling, rising):
        if used == full:
            return 1
        available = full & ~(used | falling | rising)
        total = 0
        while available:
            bit = available & -available
            available -= bit
            total += extend(used | bit, (falling | bit) >> 1, (rising | bit) << 1)
        return total

    return extend(0, 0, 0)


def direct(n):
    rows = range(n)
    pairs = list(combinations(rows, 2))
    count = crossed = 0
    for p in permutations(rows):
        safe = all(abs(p[i]-p[r]) != r-i for i, r in pairs)
        labels = (len({p[i]-i for i in rows}) == n and len({p[i]+i for i in rows}) == n)
        assert safe == labels
        if safe:
            count += 1
            for i, r in pairs:
                assert p[r]-i != p[i]-r and p[r]+i != p[i]+r
                crossed += 1
    assert crossed == count * comb(n, 2)
    return count, crossed


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("assertions required")
    print("n direct_count bit_count signed_sieve crossed_pairs")
    for n in range(10):
        count, pairs = direct(n)
        second = search(n)
        assert count == second
        third = sieve(n) if n <= 4 else "-"
        assert third == "-" or count == third
        print(n, count, second, third, pairs)
