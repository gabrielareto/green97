"""Exact finite checks of thinning, survival and owner counts.
For each listed model test every legal permutation and all its nonempty
subsets. Test survival counts against owner counts via binomial identities.
Include one board where d=2 labels cannot even be grouped into two colours.
"""
from collections import Counter
from itertools import combinations, permutations
from math import comb
from fractions import Fraction


def nonseparable(n):
    # The diagonal cells of a triple each meet both neighbours on different
    # extras. Their intersection graph is a triangle, so the extra labels
    # cannot be partitioned into two classes each covering every cell once.
    assert n >= 4
    def extras(i,j):
        if i==j and i<3:
            return {('triangle',i),('triangle',(i+1)%3)}
        return {('private_a',i,j),('private_b',i,j)}
    return extras


def choose(n,r):
    return comb(n,r) if 0<=r<=n else 0


def check(name,n,F):
    E = {(i,j):F(i,j) for i in range(n) for j in range(n)}
    d = len(E[0,0])
    assert d>0 and all(len(D)==d for D in E.values())
    A = {e:D|{('row',e[0]),('col',e[1])} for e,D in E.items()}
    for a,b in combinations(A,2):
        assert len(A[a]&A[b])<=1
    conflicts = [(a,b) for a,b in combinations(A,2) if E[a]&E[b]]
    assert len(conflicts)*2 <= d*n**3
    labels = set().union(*A.values())
    support = {z:[e for e in A if z in A[e]] for z in labels}
    B = {(i,j):{(u,v) for u,v in E if i!=u and j!=v and E[i,v] & E[u,j]} for i,j in E}
    assert max(map(len,B.values()))<=d*(n-1)
    tests,sols,subsets = 0,0,0
    two = []
    hist = Counter()
    union3 = Counter()
    for perm in permutations(range(n)):
        S = set(enumerate(perm))
        owner = {z:i for i,j in S for z in A[i,j]}
        if len(owner)!=n*(d+2):
            continue
        sols += 1
        O = {e:{owner[z] for z in A[e] if z in owner} for e in E}
        V = labels-set(owner)
        S_rows = [A[i,j] for i,j in enumerate(perm)]
        for e in E:
            assert len(O[e])==(1 if e in S else 2+len(E[e]-V))
        counts = Counter()
        for a,b in conflicts:
            t = {owner['row',a[0]],owner['row',b[0]],owner['col',a[1]],owner['col',b[1]]}
            counts[len(t)] += 1
            if len(t)==2:
                assert a not in S and b not in S
                assert (a[0],b[1]) in S and (b[0],a[1]) in S
        assert counts[3] <= 4*d*n*n
        assert 2*counts[2] == sum(len(S&B[e]) for e in S)
        two.append(counts[2])
        hist.update(counts)
        for m in range(1,n+1):
            # No owner-set shortcuts for actual counts.
            actual = Counter()
            live = Counter()
            orderpairs = Counter()
            each = Counter()
            for T in combinations(range(n),m):
                subsets += 1
                dead = set().union(*(S_rows[t] for t in range(n) if t not in T))
                current = labels-dead
                avail = {e for e in E if not A[e]&dead}
                each.update(avail)
                live.update(current)
                if m==3 and any(a in avail and b in avail for a,b in conflicts):
                    union3['bad'] += 1
                if m==3:
                    union3['all'] += 1
                for a,b in conflicts:
                    if a in avail and b in avail:
                        actual[len(O[a]|O[b])] += 1
                    if {('row',a[0]),('row',b[0]),('col',a[1]),('col',b[1])} <= current:
                        orderpairs['retained'] += 1
            # Conditional probability of every cell given each of its labels.
            for z in labels:
                b = int(z in owner)
                assert live[z] == choose(n-b,m-b)
                for e in support[z]:
                    if e in S:
                        r = 0
                    else:
                        # Count additional owners required for survival.
                        r = int(z in E[e])+1+len((E[e]-{z})-V)
                    assert each[e] == choose(n-b-r,m-b-r)
                    tests += 1
            assert orderpairs['retained']==sum(counts[r]*choose(n-r,m-r) for r in (2,3,4))
            assert actual == Counter({r:sum(choose(n-r,m-r) for a,b in conflicts if len(O[a]|O[b])==r) for r in range(2,n+1)})
    print(f'{name:17s} n={n} d={d} solutions={sols:4d} subsets={subsets:6d} checks={tests:7d} '
          f'owners2,3,4={[hist[i] for i in (2,3,4)]} two-mean={Fraction(sum(two),sols)} '
          f'two-max={max(two)} nonterminal(m=3)={Fraction(union3["bad"],union3["all"])}')


if __name__=="__main__":
    check('sum',6,lambda i,j:{('s',i+j)})
    check('queens',7,lambda i,j:{('s',i+j),('t',i-j)})
    check('slopes',7,lambda i,j:{('s',i+j),('t',2*i-j)})
    check('slopes+private',6,lambda i,j:{('s',i+j),('t',2*i-j),('private',i,j)})
    check('parity',6,lambda i,j:{('p',i%2,(i+j)%6)})
    check('nonseparable',5,nonseparable(5))

    # This family has d=n-1, outside the fixed-d hypothesis.
    for n in range(3,9):
        A = {(i,j):({('pair',j,l) for l in range(n) if l!=j} if i==0
                   else {('pair',l,j) for l in range(n) if l!=j} if i==1
                   else {('private',i,j,l) for l in range(n-1)})
             for i in range(n) for j in range(n)}
        assert all(len(a)==n-1 for a in A.values())
        assert all(len(A[e]&A[f])+int(e[0]==f[0])+int(e[1]==f[1])<=1
                   for e,f in combinations(A,2))
        degrees = Counter(z for a in A.values() for z in a)
        assert Fraction(max(degrees.values()),n) <= Fraction(2,3)
        sols = sum(len(set().union(*(A[i,p[i]] for i in range(n))))==n*(n-1)
                   for p in permutations(range(n)))
        assert sols==0
    print('Outside fixed-d asymptotics: d=n-1, n=3..8, uniform slack >=1/3 and no solution.')
