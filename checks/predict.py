"""Independent construction from the defining incidence matrix. Python + NumPy."""
import os
for k0 in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k0]="1"
import csv,math,numpy as np
def check(n,r,q):
    assert n%2==1 and 1<=r<n
    lab=4*n+2*n*r
    I=np.zeros((lab,n*n))
    for i in range(n):
        for j in range(n):
            pos=i*n+j
            c=(2*n+(i+j)%n, 3*n+(i-j)%n) if i<n-r else (4*n+2*(pos-(n-r)*n),4*n+2*(pos-(n-r)*n)+1)
            I[[i,n+j,*c],pos]=1.
    cross=I.T@I
    np.fill_diagonal(cross,0)
    assert cross.max()<=1
    alpha,beta=r/n,1-1/n
    b=np.r_[np.repeat(1/(alpha**2*math.sqrt(n)),n-r),np.repeat(1/(beta**2*math.sqrt(n)),r),
            np.repeat(1/math.sqrt(n),n),np.repeat(alpha,2*n),np.repeat(beta,2*n*r)]
    s=b.copy(); s[:2*n]=0
    z=np.log(b);p=np.exp(I.T@z)
    assert abs(p-1/n).max()<2e-15 and abs(I@p+s-1).max()<2e-14
    g=np.r_[np.ones(n),-np.ones(n),np.zeros(lab-2*n)]/math.sqrt(2*n)
    M=(I*p)@I.T+np.diag(s)
    B=M+np.outer(g,g)
    val=np.linalg.eigvalsh(B)
    assert val.min()>0 and abs(M@g).max()<1.e-12
    logt=-n*math.log(n)-2*n-z.sum()
    assert abs(logt-(-2*n-2*r*math.log(alpha)-2*r*(n-1)*math.log(beta)))<2e-12
    lf=math.lgamma(n+1)+logt+0.5*(math.log(2)-np.log(val).sum())-1.5
    # In the row of ordinary labels set x_i=-2, on both modular families x_l=1.
    # Subtract projection onto the row-column gauge.
    x=np.r_[np.repeat(-2,n-r),np.zeros(n+r),np.ones(2*n),np.zeros(2*r*n)]
    x-=g*(g@x)
    assert abs(I.T@x).max()<1.e-13
    assert abs(x@B@x/(x@x)-alpha/(2-alpha**2))<1.e-12
    return val[0],math.exp(lf),q*math.exp(-lf)
if __name__=="__main__":
    with open("wrap.csv") as f:
        print("n r Q shifted_gap F Q/F")
        for a,b,q in csv.reader(list(f)[1:]):
            n,r,t=map(int,(a,b,q));g,F,ratio=check(n,r,t)
            print(n,r,t,format(g,'.7g'),format(F,'.9g'),format(ratio,'.9g'))

