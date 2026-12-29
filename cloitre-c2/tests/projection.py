"""Finite exact checks of truncated projections on synthetic full boards.
Use the C1 rational test array with a four-cell perturbation destroying
independent row/column reflections but preserving transpose and central
inversion. Only those two symmetries are needed for the gain.
"""
if not __debug__:
    raise RuntimeError("Run without -O")
import sympy as sp
from fractions import Fraction as F
from check import rational, lines

def verify(n):
    p=sp.Matrix(rational(n))
    # Row and column sums are fixed; the largest change to any load is 2/(256n).
    e=sp.Rational(1,256*n)
    for i in (0,n-1):
        for j in (0,n-1):
            p[i,j]+=e if i==j else -e
    assert p[0,0]!=p[0,n-1]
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
    for i in range(k):
        assert sum(K.row(i)) < 1 and sum(K.col(i)) < 1
    D=sp.eye(2*k)
    D[:k,k:]=K
    D[k:,:k]=K.T
    X=B*D.inv()*B.T
    gain=F(0)
    for i in range(n):
        x=F(2*i+1-n,2)
        h=max(i,n-1-i)
        t=sp.Matrix([u if abs(u)<=h else 0 for u in range(1-n,n)])
        d=sum(j*j for j in range(1,h+1))
        gain+=x*x/d
        for sign,a in [(1,i),(-1,i+n)]:
            v=(sign*t).col_join(t)
            assert D*v==v and v.dot(v)==4*d
            assert B.row(a).dot(v)==2*x
            assert 2*X[a,a]>=B.row(a).dot(B.row(a))+x*x/d
    r,b=divmod(n,2)
    assert gain==sum(F(3*(2*j+b+1)**2,(r+b+j)*(r+b+j+1)*(2*(r+b+j)+1)) for j in range(r))
    assert gain>=F(2,5)
    assert X.trace()>=2*sp.trace(p*p.T)+gain
    print(n,gain)

if __name__=="__main__":
    for n in range(4,13):
        verify(n)
