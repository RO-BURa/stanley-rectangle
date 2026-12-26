"""Random attack on the case analysis of PROOF.md, section 6 (sanity check, floating point).
Samples sides satisfying the listed facts, random slopes, and evaluates the bound e(sides, slopes)."""
import numpy as np
from scipy.optimize import linprog
r=np.random.default_rng(5); N=1_500_000; k=2**.5/4; bt=1-2**-.5
def slopes(n): return np.abs(np.tan(r.uniform(0,1.57,n)))*r.choice([1,.1],n)
def opp(p,q): return np.maximum(p,q)+.5*np.minimum(p,q)
def opp2(p,q): m=np.minimum(p,q); return np.maximum(p,q)+.8*np.minimum(m,1)+np.maximum(m-1,0)-1/16
def G(x): return np.minimum(x+2/3,(x+3)/2)
def same2(p,q): return np.sqrt(1+np.minimum(p,q)**2)-1+abs(p-q)
def report(nm,vals,limit): print(f'{nm}: {len(vals)} samples, max(e - allowed) = {np.max(vals-limit):.5f}')
def sides(lo,hi,rows,ok=None):
    """rows: (ca,cb,cc,cd,cx,rhs) meaning ca*a+..+cx*x <= rhs. Random mixtures of random vertices, biased to the boundary."""
    A=np.array([w[:5] for w in rows],float); h=np.array([w[5] for w in rows],float); V=[]
    for _ in range(1500):
        o=linprog(r.normal(size=5),A_ub=A,b_ub=h,bounds=[(0,1)]*4+[(lo,hi)],method='highs')
        if o.status==0: V.append(o.x)
    V=np.unique(np.round(V,12),axis=0); K=5
    w=r.dirichlet([.3]*K,N); z=np.einsum('ij,ijk->ik',w,V[r.integers(0,len(V),(N,K))])
    z=np.vstack([z,np.repeat(V,2000,axis=0)]); a,b,c,d,x=z.T
    if ok is not None: m=ok(a,b,c,d,x); a,b,c,d,x=[t[m] for t in(a,b,c,d,x)]
    return x,a,b,c,d
def beta(b): return np.minimum(bt*b,np.maximum(b-b*b,0))
# P4 (two ranges of x, because the target changes at 5/3)
for lo,hi,tr in((4/3,5/3,(-1,-1,-1,-1,1,-2/3)),(5/3,2,(-1,-1,-1,-1,.5,-1.5))):
  x,a,b,c,d=sides(lo,hi,[tr,(1,0,0,1,-1,0),(0,1,0,1,0,1),(0,0,1,1,0,1),(1,1-bt,1,0,-1,0),(-1,-1,-1,0,1,0)])
  n=len(a);p,q=slopes(n),slopes(n);W=1-d;mx=np.maximum
  E=[np.where(p>=q,p*(1-a)-(p-q)*b-q*c,-9),
     (p+q)*W-p*a-q*c-b*opp(p,q)+k*b*(p+q),
     np.where(q>=p,p+(q-p)*W-p*a-(q-p)*b-q*c+k*b*(q-p),-9),
     p*(1-a)+q*(W-c)-b*opp(p,q)+c*q/4,
     np.where(q>=p,q*W-p*a-(q-p)*b-q*c+c*q/4,-9),
     np.where(p>=q,p*W-p*a-(p-q)*b-q*c+k*b*(p-q)+c*q/4,-9)]
  report('P4',np.max(E,axis=0),0)
# P6
x,a,b,c,d=sides(4/3,5/3,[(-1,-1,-1,-1,1,-2/3),(1,1,0,0,-1,0),(1,0,1,0,-1,0),(1,0,0,1,-1,0),(0,1,1-bt,1,0,1),(0,-1,-1,-1,0,-1)])
n=len(a);p,q=slopes(n),slopes(n);V=x-a
E=[]
s0=np.maximum(p,q)*V-p*b-q*d-abs(p-q)*c      # same sign
E+=[np.where(p>=q,s0+p*b/4,-9),np.where(p>=q,s0+k*(p-q)*c+q*d/4,-9),np.where(q>=p,s0+q*d/4,-9),np.where(q>=p,s0+k*(q-p)*c+p*b/4,-9)]
o=(p+q)*V-p*b-q*d-c*opp(p,q); E+=[o+k*(p+q)*c,o+(p*b+q*d)/4]
report('P6',np.max(E,axis=0),0)
# P1 (c >= d)
x,a,b,c,d=sides(4/3,5/3,[(-1,-1,-1,-1,1,-2/3),(0,0,1,1,0,1),(0,0,-1,1,0,0),(1,1,0,0,-1,0),(1,1-bt,1,0,-1,0),(1,1-bt,0,1,-1,0)])
n=len(a);p,q=slopes(n),slopes(n)
E=[p*(1-a)+q*(1-c)-b*opp2(p,q),np.maximum(p,q)-p*a-q*c-b*same2(p,q)]
report('P1',np.max(E,axis=0),1/6)
# P11
x,a,b,c,d=sides(4/3,5/3,[(-1,-1,-1,-1,1,-2/3),(1,0,0,1,0,1),(0,0,1,1,0,1),(1,1-bt,1,0,-1,0),(1,1-bt,0,1,-1,0)],lambda a,b,c,d,x:(a+b+c<=x+beta(b))&(a+b+d<=x+beta(b)))
if len(a):
    n=len(a);p,q=slopes(n),slopes(n)
    E=[p*(1-a)+q*(1-c)-b*opp2(p,q),np.maximum(p,q)-p*a-q*c-b*same2(p,q)]
    report('P11',np.max(E,axis=0),a+b+c-x)
