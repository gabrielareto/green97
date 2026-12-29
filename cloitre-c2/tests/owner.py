"""Finite check of availability and the weighted upper estimate, C2 p.4.
Exhaust pending sets equally at each size, instead of enumerating all orders.
Synthetic rational weights satisfy row/column and vacancy loads. The
availability bound does not require the exponential factorization.
"""
from check import rational, lines, F, count
from itertools import permutations, combinations
from math import comb
from collections import Counter

def check(n):
    p=rational(n)
    cells={}
    slacks={frozenset([(f,k)]):F(1) for f in (2,3) for k in range(1-n,n)}
    for i in range(n):
        for j in range(n):
            d,t=lines(i,j,n)
            labels=frozenset([(0,i),(1,j),(2,d),(3,t)])
            cells[i,j]=labels
            for key in [(2,d),(3,t)]: slacks[frozenset([key])]-=p[i][j]
    num=0
    total=0
    for v in permutations(range(n)):
        chosen=[cells[i,j] for i,j in enumerate(v)]
        used=frozenset().union(*chosen)
        if len(used)!=4*n:continue
        num+=1
        objects=chosen+[marker for marker in slacks if not marker&used]
        a=len(objects)
        assert a==3*n-2
        for j in range(1,a+1):
            t=Counter()
            for pending in combinations(objects,j):
                labels=frozenset().union(*pending)
                t.update(y for y in [*cells.values(),*slacks] if y<=labels)
                total+=1
            cases=comb(a,j)
            for y in [*cells.values(),*slacks]:
                k=1 if y in objects or len(y)==1 else 4
                assert t[y]==(comb(a-k,j-k) if j>=k else 0)
            h=F(j,a)**3+max(map(max,p))
            Z=sum(t[y]*p[i][l] for (i,l),y in cells.items())/h+sum(t[y]*s for y,s in slacks.items())
            assert Z<=j*cases
    assert num==count(n)
    print("n solutions nonempty-pending-sets",n,num,total)
if __name__=='__main__':
    check(4)
    check(5)
