"""Local deletion on boards with holes. Run python mixed.py [8 24 ...]."""
from math import log,lgamma
from itertools import combinations
import numpy as np
from scipy import sparse
from scipy.linalg import cholesky,cho_solve,solve_triangular
from scipy.optimize import brentq
import sys
def setup(m):
    # Rows and columns numbered from zero. The first and second rows have
    # a common available column, while the first and third have none.
    assert m%16==8
    cd=[]; orbit=[]; L={}; pairs=set()
    for i in range(m):
        for j in range(m):
            t=(i-j)%4
            if t>1: continue
            labels=[('R',i),('C',j),('A',(i+j)%m,i%4),('B',(i-j)%m,i%8 if not t else i//2),('P',i,j)]
            r=[L.setdefault(x,len(L)) for x in labels]
            for a,b in combinations(sorted(r),2):
                assert (a,b) not in pairs
                pairs.add((a,b))
            cd.append(r); orbit.append((i%2,t))
    # q and p are the two cell weights. q + p = 4/m.
    def ratio(q,sz):
        return q/((1-m*q/4)*(1-sz*q)*(1-q))
    q=brentq(lambda q: ratio(q,m//8)-ratio(4/m-q,2),1/m,3/m,xtol=1.e-30)
    p=4/m-q
    cd=np.array(cd)
    n=len(L)
    x=sparse.csr_matrix((np.ones(cd.size),(np.repeat(np.arange(len(cd)),5),cd.ravel())),shape=(len(cd),n))
    g=np.array([{'R':1.,'C':-1.}.get(a[0],0.) for a in L])
    s=1-x.T@np.array([q if t==0 else p for _,t in orbit])
    s[g!=0]=np.sqrt(ratio(q,m//8))
    return cd,x,g,np.log(s),orbit

def getmetrics(x,g,z,solve=False):
    m=int(np.sum(g==1))
    v=g/np.sqrt(2*m)
    for it in range(12):
        p=np.exp(x@z)
        s=np.exp(z)*(g==0)
        f=x.T@p+s-1
        if np.max(abs(f))<=1.e-13: break
        assert solve
        def hessian(t):
            return x.T@(p*(x@t))+s*t+v*(v@t)
        lin=sparse.linalg.LinearOperator((len(z),len(z)),matvec=hessian,dtype=float)
        h,info=sparse.linalg.cg(lin,f,rtol=3.e-14)
        assert info==0
        z=z-h
    else: raise ValueError('Newton residual too large')
    J=(x.T@x.multiply(p[:,None])).tocsr()
    J.setdiag(0); J.eliminate_zeros()
    K=J.toarray()+np.outer(v,v)
    K[np.diag_indices_from(K)]+=1
    L=cholesky(K,lower=True,check_finite=True)
    ld=2*np.log(L.diagonal()).sum()
    T=lgamma(m+1)-m*log(m)-3*m-z.sum()
    return z,p,s,J,K,L,ld,T-ld/2-3*p@p,np.max(abs(f))

def test(m):
    cd,x,g,z,orbit=setup(m)
    z,p,s,J,K,L,ld,lf,f=getmetrics(x,g,z)
    H=cho_solve((L,True),np.eye(len(z)))
    # C = J(H−E)J. Only its diagonal is needed.
    Cdiag=np.sum((J@H).T*J.toarray(),axis=1)-g*g/(2*m)
    y=s@Cdiag; B=(p*p)@(x@(1-s))
    minor=trace2=deterr=move=mean=tot=0
    for o in sorted(set(orbit)):
        e=orbit.index(o)
        assert orbit.count(o)==m*m//8
        kill=cd[e]
        keep=np.setdiff1d(np.arange(len(z)),kill)
        hit=(x[:,kill].sum(axis=1).A.ravel()>0)
        ch=x[~hit][:,keep]
        z1,p1,s1,J1,K1,L1,ld1,lf1,f1=getmetrics(ch,g[keep],z[keep],True)
        f=max(f,f1)
        H0=H[np.ix_(kill,kill)]
        A=J1-J[keep][:,keep]
        # Check the minor identity by congruence with the Cholesky factor
        # of the unrenormalised parent principal block.
        K0=K[np.ix_(keep,keep)]
        C0=cholesky(K0,lower=True)
        B0=solve_triangular(C0,A.toarray(),lower=True)
        D0=solve_triangular(C0,B0.T,lower=True)
        D0[np.diag_indices_from(D0)]+=1
        rhs=np.linalg.slogdet(H0)[1]-np.log1p(-1/m)+2*np.log(cholesky(D0,lower=True).diagonal()).sum()
        minor=max(minor,abs(ld1-ld-rhs))
        # Check tr(A²) by summing over lost and disjoint cells separately.
        A2=A.multiply(A).sum()
        hit[e]=False
        rhs=12*(p[hit]@p[hit])
        hit[e]=True
        rhs+=20*np.linalg.norm(p1-p[~hit])**2
        trace2=max(trace2,abs(A2-rhs))
        rhs=Cdiag[kill].sum()+A.multiply(H[np.ix_(keep,keep)]).sum()-A2/2
        deterr=max(deterr,abs(ld1-ld-rhs))
        move=max(move,np.abs(z1-z[keep]+H[np.ix_(keep,kill)].sum(axis=1)).max())
        mass=p[e]*orbit.count(o)
        mean+=mass*(ld1-ld)
        tot+=mass*np.expm1(lf1-lf-np.log(p[e]))
        del C0,B0,D0,K0,K1,L1
    assert minor < 1e-10 and trace2 < 1e-10
    print(m,len(g),*('%+.6g'%a for a in [f,minor,trace2,m*m*move,m*m*deterr,m*(mean-y+6*B),m*tot]),flush=True)
if __name__=='__main__':
    print("m N balance |minor| |trace2| m²|move| m²|logdet| m*mean m²*(Z−1)")
    for m in (map(int,sys.argv[1:]) if len(sys.argv)>1 else [8,24,40,56,72]):
        test(m)
