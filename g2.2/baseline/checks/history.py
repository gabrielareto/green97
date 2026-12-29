"""Finite audit of the entropy chain identity and conditional marker test.

Counts all unordered prefix sets, not just histories along a sampled path.
Given a prefix set each of its orderings is equally likely under both
conditional laws. Dropping that order therefore leaves their KL unchanged.
Assertions concerning availability and test probabilities use integers.
The final logarithms use floating point. No asymptotic inference.
"""
from itertools import permutations, combinations
from collections import Counter
from math import comb, log, fsum
from fractions import Fraction as F

def board(n, model):
    cells = {}
    extras = set()
    for i in range(n):
        for j in range(n):
            colors = (('sum', i+j),)
            if model == 'queens':
                colors += (('diff', i-j),)
            e = ('cell',i,j)
            cells[e] = frozenset((('row',i),('col',j))+colors)
            extras.update(colors)
    markers = {('marker',l):frozenset((l,)) for l in extras}
    labels = dict(cells)
    labels.update(markers)
    solutions=[]
    for p in permutations(range(n)):
        s=tuple(('cell',i,j) for i,j in enumerate(p))
        used=frozenset.union(*(cells[e] for e in s))
        if len(used)==sum(len(cells[e]) for e in s):
            solutions.append(s + tuple(y for y in sorted(markers) if markers[y].isdisjoint(used)))
    return labels,solutions

def audit(n,model,condition):
    labels,solutions=board(n,model)
    if condition:
        solutions=[s for s in solutions if s[0]==solutions[0][0]]
    size=len(solutions)
    assert size
    a=len(solutions[0])
    k=len(labels[solutions[0][0]])
    assert all(len(s)==a for s in solutions)
    inc=Counter(y for s in solutions for y in s)
    weights={y:F(freq,size) for y,freq in inc.items()}
    y_markers=[y for y in inc if y[0]=='marker']
    entropy=fsum(-float(w)*log(w) for w in weights.values())
    loss=[]
    adjustment=[]
    tests=0
    for j in range(1,a+1):
        history=Counter()
        next_counts={y:Counter() for y in inc}
        for s in solutions:
            for start in combinations(s,a-j):
                h=frozenset(start)
                history[h]+=1
                for y in s:
                    if y not in h:
                        next_counts[y][h]+=1
        used={h:frozenset().union(*(labels[o] for o in h)) for h in history}
        total=size*comb(a,j)
        assert sum(history.values())==total
        tj=F(comb(j-1,k-1),comb(a-1,k-1))
        for y,w in weights.items():
            R={h:v for h,v in history.items() if not (labels[y] & used[h])}
            P=next_counts[y]
            pr=sum(R.values())
            pp=sum(P.values())
            assert F(pp,total*j)==w/a
            expected=F(j,a)
            if y[0]=='cell':
                expected*=w+(1-w)*tj
                adjustment.append(float(w/a)*log(w+(1-w)*tj))
            assert F(pr,total)==expected
            kl=fsum((v/pp)*log(F(v*pr,pp*R[h])) for h,v in P.items())
            assert kl>=-1e-12
            loss.append(float(w/a)*kl)
            if y[0]=='marker' and j==a//2:
                for t in range(1,min(2*(k-2)-1,a-j)+1):
                    for test in combinations([l for l in y_markers if l!=y],t):
                        D=set(test)
                        c=F(comb(a-j,t),comb(a-1,t))
                        nd=sum(D.issubset(s) for s in solutions)
                        ndy=sum(D.issubset(s) and y in s for s in solutions)
                        assert F(sum(v for h,v in R.items() if D<=h),pr)==c*F(nd,size)
                        assert F(sum(v for h,v in P.items() if D<=h),pp)==c*F(ndy,inc[y])
                        tests+=1
    gap=log(size)+fsum(loss)-entropy-fsum(adjustment)
    assert abs(gap)<1.e-11
    print(model,n,'conditioned' if condition else 'all','solutions',size,
          'objects',a,'marker tests',tests,'loss',round(fsum(loss),8),
          'identity error < 1e-11')
if __name__=="__main__":
    for model,n in [('sum',4),('sum',5),('queens',5)]:
        for condition in (False,True):
            audit(n,model,condition)
