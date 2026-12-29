"""C2. Compare the three analytic expansions to independently rebalanced
children. Keep all unused labels and include dilute asymmetric supports.
Floating point diagnostics, no asymptotic inference. Run with assertions."""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key]="1"
import numpy as np
from drift import balance, board, delete
import math
if not __debug__:
    raise RuntimeError("Run without -O")

def terms(state,z,S,bare):
    m,u,edges=state
    T=math.lgamma(m+1)-m*math.log(m)-2*m-z.sum()
    G=2*(T-bare)+math.log(2)
    return np.array([2*T,G,S])

def stress(state):
    m,u,edges=state
    z,bare,S,p,res=balance(state)
    base=terms(state,z,S,bare)
    R=np.zeros((u,len(p)))
    R[edges,np.arange(len(p))[:,None]]=1.
    v=R@p
    E=np.r_[np.ones(m),-np.ones(m),np.zeros(u-2*m)]
    E=np.outer(E,E)/(2*m)
    M=np.diag(1-v)+(R*p)@R.T
    H=np.linalg.inv(M+E)
    psi=H-np.eye(u)
    t=np.sum(R*(psi@R),axis=0)-np.diag(psi)@R
    C=np.diag(psi+E)@R
    W=H@R
    ka=(p*t)@R.T@W
    kh=p**2@R.T@R
    k2=p**2@R.T@W
    pred=np.stack((-6*p-t-C, -C-ka-3*kh, kh-2*k2),axis=1)
    leading=pred @ np.array([1.,-1.,-3.])
    assert abs(p@leading)<1e-8
    assert np.max(abs(leading-((p*(6*p+t))@R.T@W-6*p-t)))<1e-10
    true=[]
    for e,w in zip(edges,p):
        child,live=delete(state,e)
        z1,bare1,S1,p1,err=balance(child,z[live])
        res=max(res,err)
        true.append(terms(child,z1,S1,bare1)-base-np.array([2*math.log(w),0,0]))
    scaled=m*m*(np.array(true)-pred)
    assert np.isfinite(scaled).all()
    bias=(p@scaled)@np.array([.5,-.5,-1.5])/m
    print(m,u,len(edges), *(round(x,6) for x in np.max(abs(scaled),axis=0)),
          round(bias,6),"%.2g"%res,flush=True)
    return p,scaled

def diluted(m,private=False):
    # Axes with two missing offsets on a disjoint cyclic pattern.
    # Label positions are ordinary integer coordinates with wide row gaps.
    rows=np.arange(m)*(m+1) if private else (np.arange(m)//2)*(2*m+2)+np.arange(m)%2
    pairs=[(i,j) for i in range(m) for j in range(m) if (j-i)%m not in (0,1)]
    s=2*m
    labels=[]
    for sign in (-1,1):
        uq,inv=np.unique([rows[i]+sign*j for i,j in pairs],return_inverse=True)
        labels.append(s+inv)
        s+=len(uq)
    edges=np.column_stack(([i for i,j in pairs],[m+j for i,j in pairs],*labels))
    return m,s,edges

if __name__=="__main__":
    print("m labels choices m²*max|residual| for 2T G S, m²*mean(d), balance error")
    for n in (12,18,24,32):
        s=board(n)
        stress(s)
        stress(delete(s,s[2][n+3])[0])
    for m in (8,12,16):
        for private in (False, True):
            s=diluted(m,private)
            a=stress(s)
            if m==8:
                b=stress((m,s[1]+101,s[2]))
                for x,y in zip(a,b):
                    assert np.max(abs(x-y))<1e-8
