"""Exact finite checks for G2.1, half-size colour classes. Python 3.10+.

This is a test of the determinant, the finite colouring examples and a
possible misreading of the limit. It does not test convergence by sampling.
No input files, hidden data, floating-point arithmetic or network access.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import factorial

if not __debug__:
    raise SystemExit("Run Python without optimization so assertions execute.")


def det(rows):
    """Integer Bareiss elimination, with row pivoting and exact division."""
    a = [list(row) for row in rows]
    prev = sign = 1
    for j in range(len(a)-1):
        p = next((i for i in range(j, len(a)) if a[i][j]), None)
        if p is None:
            return 0
        if p != j:
            sign = -sign
            a[j], a[p] = a[p], a[j]
        for i in range(j+1, len(a)):
            for k in range(j+1, len(a)):
                v = a[i][k]*a[j][j] - a[i][j]*a[j][k]
                a[i][k], rem = divmod(v, prev)
                assert rem == 0
        prev = a[j][j]
    return a[-1][-1] * sign


def psd(rows):
    """Exact Schur test for symmetric nonnegative semidefiniteness."""
    a = [list(row) for row in rows]
    prev = 1
    for j in range(len(a)):
        if a[j][j] < 0:
            return False
        if a[j][j] == 0:
            if any(a[j][j+1:]):
                return False
            continue
        for i in range(j+1, len(a)):
            for k in range(j+1, len(a)):
                v = a[i][k]*a[j][j] - a[i][j]*a[j][k]
                a[i][k], rem = divmod(v, prev)
                assert rem == 0
        prev = a[j][j]
    return True


def axes(n, blocks):
    assert len(blocks) == 2*n
    assert sorted(x for b in blocks for x in b) == list(range(n*n))
    for block in blocks:
        assert len(block) == n//2
        q = tuple(i for x in block for i in (x//n, n+x%n))
        assert len(set(q)) == n
        yield q


def reduced_input(n, blocks):
    # Return n^2 times the centered Gram matrix.
    p = [[-n//2]*(2*n) for _ in range(2*n)]
    for q in axes(n, blocks):
        for i in q:
            for j in q:
                p[i][j] += 1
    return tuple(tuple(r) for r in p)


@lru_cache(None)
def spectrum(t):
    m = len(t)
    n = m//2
    assert sum(t[i][i] for i in range(m)) == n*n
    assert all(sum(r[:n]) == sum(r[n:]) == 0 for r in t)
    assert psd(t)
    def complement(c):
        return [[n*n*(i == j) - c*t[i][j] for j in range(m)] for i in range(m)]
    assert psd(complement(2))
    answer = F(det(complement(1)), (n*n)**m)
    assert F(1,4) <= answer <= F(m-3,m-2)**(m-2)
    return answer, F(sum(x*x for r in t for x in r), n**4)


def direct(n, blocks):
    # Build the full shifted Hessian directly from cells. Scale it by 2n.
    a = [[0]*(4*n) for _ in range(4*n)]
    for b, block in enumerate(blocks, 2*n):
        a[b][b] = n
        for x in block:
            for i,j in product((x//n,n+x%n,b), repeat=2):
                a[i][j] += 2
    for i,j in product(range(2*n), repeat=2):
        a[i][j] += 1 if (i<n) == (j<n) else -1
    return F(det(a), (2*n)**(4*n))


def splits(n, signs):
    """Choose one balanced subset of rows separately for each cyclic sum."""
    return tuple(tuple(i*n + (r-i)%n for i in range(n) if (i in subset)==flag)
                 for r, subset in enumerate(signs) for flag in (True,False))


def brute(n, blocks):
    lab = {x:k for k,b in enumerate(blocks) for x in b}
    return sum(len({lab[i*n+j] for i,j in enumerate(p)}) == n
               for p in permutations(range(n)))


def scan_four():
    # A colouring at n=4 is a partition into eight disjoint nonattacking
    # pairs (row and column only). Fix the least unmatched cell each time.
    n = 4
    perms = [frozenset(4*i+j for i,j in enumerate(p)) for p in permutations(range(n))]
    mates = {x:[y for y in range(x+1,16) if x//4 != y//4 and x%4 != y%4]
             for x in range(16)}
    survives = {(x,y):sum(1<<k for k,p in enumerate(perms) if not {x,y} <= p)
                for x in mates for y in mates[x]}
    @lru_cache(None)
    def ways(left):
        if not left:
            return 1
        # A different branching order, with no counting of permutations.
        y = max(left)
        return sum(ways(left-{x,y}) for x in left if y in mates[x])
    values = Counter()
    witnesses = {}
    seen = set()
    def visit(left, blocks, mask):
        if not left:
            t = reduced_input(n,blocks)
            g, _ = spectrum(t)
            q = mask.bit_count()
            # Each of eight forbidden pairs occurs in 2! permutations.
            # A double occurrence is possible only for complementary rows
            # and columns. Three occurrences would require six rows.
            both = sum(len({x//4 for x in a+b}) == 4 and
                       len({x%4 for x in a+b}) == 4 for a,b in combinations(blocks,2))
            assert 0 <= both <= 8 and q == 8 + both
            if t not in seen:
                assert direct(n,blocks) == g
                seen.add(t)
            if (g,q) not in witnesses:
                assert brute(n,blocks) == q
                witnesses[g,q] = blocks
            values[g,q] += 1
            return
        x = min(left)
        for y in mates[x]:
            if y in left:
                visit(left-{x,y},blocks+((x,y),),mask & survives[x,y])
    all_cells = frozenset(range(16))
    visit(all_cells,(),(1<<len(perms))-1)
    assert sum(values.values()) == ways(all_cells)
    by_det = defaultdict(set)
    for g,q in values:
        by_det[g].add(q)
    print("All proper 4 by 4 partitions into pairs, modulo colour names only")
    print("partitions",sum(values.values()),"centered matrices",len(seen),
          "distinct determinants",len(by_det),"distinct (determinant,count) pairs",len(values))
    print("range of Gamma",min(by_det),max(by_det))
    print("range of Q",min(q for g,q in values),max(q for g,q in values))
    assert sum(values.values()) == 41409 and len(by_det) == 35
    assert by_det[F(9,32)] == {8,12,14}
    g = max(sorted(by_det),key=lambda d:max(by_det[d])-min(by_det[d]))
    qs = sorted(by_det[g])
    assert qs[0] < qs[-1]
    for q in (qs[0],qs[-1]):
        print("same Gamma",g,"Q",q,"pairs of 0-based row-major cell indices",witnesses[g,q])
    for g in sorted(by_det):
        print(g, "Q:multiplicity", " ".join(f"{q}:{values[g,q]}" for q in sorted(by_det[g])))


def cyclic_check():
    for n in (2,4):
        subsets = list(combinations(range(n), n//2))
        a = [spectrum(reduced_input(n,splits(n, rows)))[1]
             for rows in product(subsets,repeat=n)]
        print("cyclic splits",n,"samples",len(a),"mean trace(T^2)",sum(a)/len(a))
        assert sum(a)/len(a) == F(3*n-4,2*n*(n-1))
    for n in range(2,17,2):
        signs = tuple(range(0,n,2))
        a = splits(n,[signs]*n)
        assert direct(n,a) == spectrum(reduced_input(n,a))[0] == F(1,4)
        if n%4 == 0:
            b = splits(n,[tuple(i for i in range(n) if i%4 < 2)]*n)
            assert direct(n,b) == spectrum(reduced_input(n,b))[0] == F(9,32)
    assert not psd([[1,2],[2,1]]) and not psd([[0,1],[1,1]])
    print("PASS parity through 16 and pairs for orders 4, 8, 12, 16")


if __name__ == "__main__":
    scan_four()
    cyclic_check()
