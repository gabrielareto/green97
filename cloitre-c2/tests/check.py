"""C2 diagnostics adapted from C1. Python 3.12, NumPy, SymPy. Run without -O.
Exact rational inputs are feasible test boards, not assumed balanced.
The numerical section solves for genuine weights up to residual tolerance.
"""
from fractions import Fraction as F
from itertools import permutations
from math import comb, fsum, log
import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[v]='1'
import numpy as np
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O")

def lines(i,j,n):
    return i-j, i+j+1-n

def rational(n):
    m=n//4
    a=[1]*m+[-1]*m+[0]*(n-4*m)+[-1]*m+[1]*m
    p=[[F(16-a[i]*a[j],16*n) for j in range(n)] for i in range(n)]
    assert all(sum(row)==1 for row in p)
    loads={(f,k):F(0) for f in (0,1) for k in range(-n,n+1)}
    for i in range(n):
        for j in range(n):
            for f,k in enumerate(lines(i,j,n)):
                loads[f,k]+=p[i][j]
    assert max(loads.values())<=F(31,32)
    return p

def projection(n):
    p=sp.Matrix(rational(n))
    k=2*n-1
    B=sp.zeros(2*n,2*k)
    K=sp.zeros(k,k)
    for i in range(n):
        for j in range(n):
            r,t=lines(i,j,n)
            K[r+n-1,t+n-1]=p[i,j]
            for a in (i,n+j):
                B[a,r+n-1]=p[i,j]
                B[a,k+t+n-1]=p[i,j]
    x=sp.Matrix([sp.Rational(2*i+1-n,2) for i in range(n)])
    y=sp.Matrix(range(1-n,n))
    Y=sp.diag(y,y)
    assert K*y==K.T*y==sp.zeros(k,1)
    assert B*Y==sp.diag(x,x)*sp.Matrix([[1,1],[-1,1]])
    assert x.dot(x)/y.dot(y)==sp.Rational(n+1,4*(2*n-1))
    S=sp.trace(p*p.T)
    assert sp.trace(B*B.T)==4*S and sp.trace(K*K.T)==S
    assert sum(K)==n and F(n,k)>F(1,2)
    assert B.T*sp.Matrix([1]*n+[-1]*n)==sp.zeros(2*k,1)
    D=sp.eye(2*k)
    D[:k,k:]=K
    D[k:,:k]=K.T
    X=B*D.inv()*B.T
    assert sp.trace(X)>2*S+sp.Rational(1,4)
    for v in (x.col_join(sp.zeros(n,1)),sp.zeros(n,1).col_join(x)):
        assert (v.T*X*v)[0]>v.dot(v)/4

def lift(n):
    # No symmetry or row constraints used for the identity.
    p=[[F(1+((5*i+2*j+3)%13),20*n) for j in range(n)] for i in range(n)]
    s={(f,k):F(1) for f in (0,1) for k in range(-n,n+1)}
    for i in range(n):
        for j in range(n):
            for f,k in enumerate(lines(i,j,n)):
                s[f,k]-=p[i][j]
    delta=F(0)
    for i in range(2*n):
        for j in range(2*n):
            coarse=lines(i//2,j//2,n)
            fine=lines(i,j,2*n)
            assert sum(abs(b-2*a) for a,b in zip(coarse,fine))==1
            r=F(1)
            for f,(a,b) in enumerate(zip(coarse,fine)):
                r*=(s[f,b//2]+s[f,(b+1)//2])/(2*s[f,a])
            delta+=p[i//2][j//2]*(r-1)/2
    assert delta==sum((s[f,k+1]-s[f,k])**2/(4*s[f,k+1]*s[f,k])
                      for f in (0,1) for k in range(-n,n))

def balance(n,matrices=False):
    i,j=np.indices((n,n))
    d=i-j+n-1
    t=i+j
    a=np.ones(n)
    s=np.ones(2*n-1)
    for _ in range(4500):
        p=a[:,None]*a[None,:]*s[d]*s[t]/n
        x=p.sum(axis=1)
        z=s+np.bincount(d.ravel(),weights=p.ravel())
        err=max(np.max(abs(x-1)),np.max(abs(z-1)))
        if err<1e-14:
            break
        a/=np.sqrt(np.sqrt(x))
        s/=np.sqrt(np.sqrt(z))
    assert err<1e-14 and np.max(abs(p.sum(axis=0)-1))<2e-14
    assert np.max(abs(np.bincount(t.ravel(),weights=p.ravel())+s-1))<2e-14
    ext=np.r_[1.,s,1.]
    cap=0.5*sum(np.diff(ext)**2/(ext[:-1]*ext[1:]))
    b=-2*(n+fsum(np.log(a))+fsum(np.log(s)))
    primal=-fsum((p*np.log(n*p)).ravel())-2*fsum(s*np.log(s))-2*n
    assert abs(b-primal)<1e-12*n
    if not matrices:
        return b,cap
    k=2*n-1
    A=np.eye(2*n)
    A[:n,n:]=p
    A[n:,:n]=p.T
    D=np.eye(2*k)
    D[d,k+t]=p
    D[k+t,d]=p
    B=np.zeros((2*n,2*k))
    for r in i,n+j:
        B[r,d]=p
        B[r,k+t]=p
    g=np.r_[np.ones(n),-np.ones(n)]/np.sqrt(2*n)
    A+=np.outer(g,g)
    X=B@np.linalg.solve(D,B.T)
    H=A-X
    ld=lambda a: 2*fsum(np.log(np.linalg.cholesky(a).diagonal()))
    logG=ld(np.block([[A,B],[B.T,D]]))
    assert abs(ld(D)+ld(H)-logG)<1e-10
    S=(p*p).sum()
    assert np.trace(X)>2*S+.4 and logG+3*S<3/5
    return b,cap,(log(2)-logG-3*S)/2,err

def count(n):
    return sum(len({i+j for i,j in enumerate(v)})==n and
               len({i-j for i,j in enumerate(v)})==n
               for v in permutations(range(n)))

def local_scalars():
    p=sp.Symbol("p")
    assert sp.series(p-p/(1-p)**2-2*p-2*sp.log(1-p),p,0,3).removeO()==-p**2
    assert sp.series(sp.log(1-p*p),p,0,4).removeO()==-p**2
    assert sp.series(4*p**2/(1+p),p,0,3).removeO()==4*p**2
    S,Y,Z=sp.symbols('S Y Z')
    assert sp.expand(-3*S+Y/2-(Y-3*Z)/2-3*(Z-2*S)/2)==0
    assert F(2,3)>F(21,32)
    assert F(1)-F(1,4)-F(3,32)==F(21,32)

if __name__=='__main__':
    print("NumPy",np.__version__,"SymPy",sp.__version__)
    local_scalars()
    for n in range(4,13): projection(n)
    for n in range(1,21): lift(n)
    print("Exact scalar, projection (4..12), and lift (1..20) tests passed.")
    Q={n:count(n) for n in range(4,10)}
    assert list(Q.values())==[2,10,4,40,92,352]
    print("Direct permutation enumeration", Q, "D4 =",F(comb(8,4)*Q[4]**2,Q[8]))
    print("Floating tests: n, n*defect, n*upper, log(F/T), residual")
    for n in (4,5,6,7,8,9,15,16,30,31,32,63,64,127,128):
        b,upper,w,err=balance(n,True)
        delta=balance(2*n)[0]-2*b
        assert 0<delta<upper
        print(n,*[round(x,8) for x in (n*delta,n*upper,w)],'%.2g'%err)
