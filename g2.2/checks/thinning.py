"""Audit (16)-(17) and the overlap bound on uniform parity colourings
with 0, 1 or 2 extra private labels per cell. Use exact arithmetic.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, combinations
from math import comb, prod


def check(n, d):
    I = range(n)
    extra = {(i,j): {('a', i%2, (i+j)%n)} | {('p',b,i,j) for b in range(1,d)}
             for i in I for j in I}
    labels = {(i,j): z | {('r',i),('c',j)} for (i,j),z in extra.items()}
    T = set().union(*extra.values())
    A = set().union(*labels.values())
    support = {z:[e for e in labels if z in labels[e]] for z in A}
    assert all(len(labels[e] & labels[f]) <= 1 for e,f in combinations(labels,2))
    # p=1/n gives slack 1/2 for parity and 1-1/n for private labels.
    s = {z:1-Q(len(support[z]),n) for z in T}
    assert all(s[z] >= Q(1,2) for z in T)
    assert all(prod(s[z] for z in D) == Q(1,2)*Q(n-1,n)**(d-1) for D in extra.values())
    pairs = list(combinations(I,2))
    sol = trials = overlap = subsets = 0
    for p in permutations(I):
        chosen = set(enumerate(p))
        used = set().union(*(extra[e] for e in chosen))
        if len(used) != d*n:
            continue
        sol += 1
        good = {(i,l): {j for j in I if not (extra[i,j]|extra[l,j]) & used} for i,l in pairs}
        for m in I:
            size = m+1
            x = Q(size,n)
            h = {z:s[z]+x*(1-s[z]) for z in T}
            H = prod(h[z] for z in extra[0,0])
            assert all(prod(h[z] for z in D) == H for D in extra.values())
            # Directly delete chosen cells outside the retained set.
            live = Counter()
            hits = Counter()
            nm = Counter()
            slots = Counter()
            for retained in combinations(I,size):
                subsets += 1
                dead = set().union(*(labels[i,p[i]] for i in I if i not in retained))
                live.update(A-dead)
                for e,D in labels.items():
                    if not dead & D:
                        hits.update(D)
                for key in combinations(retained,2):
                    nm[key] += 1
                    slots[key] += sum(('c',j) not in dead for j in good[key])
            f = {z:(x if z in used else 1)/h[z] for z in T}
            for z in A:
                empirical = Q(hits[z],live[z])/(size*H)
                trial = sum(prod((f[l] for l in extra[e]-{z}), start=Q(1))
                            for e in support[z])/n
                if z in T:
                    trial *= x/h[z]
                diff = (empirical-trial)*size*H
                assert -comb(d+2,2) <= diff <= 1
                trials += 1
            if size > 1:
                for key in pairs:
                    assert nm[key] == comb(n-2,size-2)
                    assert Q(slots[key],nm[key]) >= x*len(good[key])-2
                    overlap += 1
    assert sol == {4:16,6:180}[n]
    return (sol, subsets, trials, overlap)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print('n d solutions subsets label_checks row_pair_checks')
    total = [0]*4
    for n,d in ((4,1),(4,2),(4,3),(6,2)):
        out = check(n,d)
        print(n,d,*out)
        total = [a+b for a,b in zip(total,out)]
    print('sum',*total)
    print('PASS')
