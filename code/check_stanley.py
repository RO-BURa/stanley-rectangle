"""Checks for PROOF.md.  Part 1 (superseded by check_n4.py): exact rational certificate G_4(1.27) <= 2.
Part 2: random floating-point tests of the two inequalities in the general proof (sanity check only)."""
import itertools, random
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
X0=F(127,100); LAM=[F(1),F(11,10),F(6,5),F(13,10),F(7,5)]
def patterns(n):
    P=list(itertools.combinations(range(n),2)); seen=set()
    def acyc(ed):
        r=set(range(n))
        while r:
            s=[v for v in r if not any(b==v and a in r for a,b in ed)]
            if not s: return False
            r-=set(s)
        return True
    for c in itertools.product(range(4),repeat=len(P)):
        E=[[],[]]
        for p,k in zip(P,c): E[k//2].append(p if k%2==0 else p[::-1])
        if not(acyc(E[0]) and acyc(E[1])): continue
        key=min((tuple(sorted((q[a],q[b])[::-1 if rx else 1] for a,b in E[0])),tuple(sorted((q[a],q[b])[::-1 if ry else 1] for a,b in E[1])))
            for rx in(0,1) for ry in(0,1) for q in itertools.permutations(range(n)))
        seen.add(key)
    return sorted(seen)
def system(pt,n,x):  # variables s,h,g,cx,cy >= 0;  A z <= b
    A=[];b=[]
    def row(d,r):
        v=[F(0)]*(5*n)
        for k,c in d: v[k]+=c
        A.append(v); b.append(F(r))
    for i in range(n):
        for l in LAM: row([(i,F(1)),(n+i,-1/l),(2*n+i,-l)],0)
        row([(2*n+i,F(1)),(n+i,F(-1))],0); row([(n+i,F(1)),(2*n+i,F(-2))],0)
    for ax,L in((0,x),(1,F(1))):
        o=(3+ax)*n
        for i in range(n): row([(n+i,F(1)),(o+i,F(-1))],0); row([(n+i,F(1)),(o+i,F(1))],L)
        for a,c in pt[ax]: row([(o+a,F(1)),(o+c,F(-1)),(2*n+a,F(1)),(2*n+c,F(1))],0)
    return A,b
def exact(pt):
    A,b=system(pt,4,X0); c=[1]*4+[0]*16
    # dual: y>=0, A^T y >= c, b.y <= 2 ; push for small support, then rationalise
    Af=np.array(A,float); bf=np.array(b,float); rng=np.random.default_rng(0)
    for tr in range(12):
        w=np.ones(len(b)) if tr==0 else rng.uniform(.2,1,len(b))
        r=linprog(w,A_ub=np.vstack([-Af.T,bf]),b_ub=np.r_[-np.array(c,float),2],bounds=(0,None),method='highs')
        if r.status: return None
        for D in(60,1000,10**5,10**7):
            y=[F(float(v)).limit_denominator(D) if v>1e-11 else F(0) for v in r.x]
            if all(v>=0 for v in y) and all(sum(A[i][j]*y[i] for i in range(len(y)))>=c[j] for j in range(20)) and sum(p*q for p,q in zip(b,y))<=2: return y
if __name__=='__main__':
    pts=patterns(4); ok=[exact(p) is not None for p in pts]
    print('Part 1: exact certificates',sum(ok),'of',len(pts),[p for p,o in zip(pts,ok) if not o])
    rnd=random.Random(1); lo=9; lo2=9
    for _ in range(400000):
        a=np.tan(rnd.uniform(-1.56,1.56))*rnd.choice([1,.1]); d=np.tan(rnd.uniform(-1.56,1.56))*rnd.choice([1,.1]); t=rnd.uniform(0,np.pi/2)
        co,s=np.cos(t),np.sin(t); rho=lambda z:abs(co+z*s)+abs(z*co-s)
        K=.5*(rho(a)+rho(d)+abs(a-d)*(co+s)); lo=min(lo,K-1-(abs(a-d)+abs(abs(a)-abs(d)))/2)
        if a*d<0: lo2=min(lo2,K-abs(a)-abs(d))
    print('Part 2: K-lemma min slack',lo,' second bound',lo2)
    worst=-9
    for _ in range(400000):
        n=rnd.randint(2,8); d=[rnd.random()*.5 for _ in range(n)]; t=[0]+[rnd.gauss(0,1)*rnd.choice([.3,1,4]) for _ in range(n-1)]+[0]; e=0
        for i in range(n):
            a,b=t[i],t[i+1]; A,B=abs(a),abs(b); op=a*b<0
            l=max(A,B)+max(0,min(A,B)-1) if op else abs(A-B)
            e+=abs(a-b)/2-l*(1-d[i])
        worst=max(worst,e-max(0,sum(d)-1))
    print('        layer inequality max(e - max(0,sum d -1)) =',worst)
