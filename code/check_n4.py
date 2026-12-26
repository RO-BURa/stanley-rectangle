"""Exact checks for PROOF.md, section 6 (G_4 on [4/3, 5/3], and the graphs left on (5/3, 2)).
Part A: for every class of graphs not treated by hand, exact rational dual solutions whose affine bounds
        alpha + beta*x stay below the target on a whole interval of x.
Part B: the one-variable polynomial inequalities behind Lemmas K' and E (Sturm root counts)."""
import sys, numpy as np, sympy as sp
from fractions import Fraction as F
from scipy.optimize import linprog
from check_stanley import patterns, system
P={'P1':(((0,1),(0,2),(0,3),(1,2),(1,3)),((2,3),)),
   'P3':(((0,1),(0,2),(0,3),(1,2),(3,2)),((1,3),)),
   'P4':(((0,1),(0,2),(0,3),(1,2)),((1,3),(2,3))),
   'P6':(((0,1),(0,2),(0,3)),((1,2),(1,3),(2,3))),
   'P11':(((0,1),(0,2),(1,2),(1,3)),((0,3),(2,3)))}
def canon(pt,n=4):
    import itertools
    return min((tuple(sorted((q[a],q[b])[::-1 if rx else 1] for a,b in pt[0])),tuple(sorted((q[a],q[b])[::-1 if ry else 1] for a,b in pt[1])))
        for rx in(0,1) for ry in(0,1) for q in itertools.permutations(range(n)))
def target(x): return min(x+F(2,3),(x+3)/2)
def cover(pt,lo,hi,depth=0):
    """list of (lo,hi) pieces with exact certificates, or None"""
    A,b0=system(pt,4,F(0)); _,b1=system(pt,4,F(1)); mid=(lo+hi)/2; c=[1]*4+[0]*16
    Af=np.array(A,float); rng=np.random.default_rng(depth)
    ok=lambda y:(all(v>=0 for v in y) and all(sum(A[i][j]*y[i] for i in range(len(y)))>=c[j] for j in range(20))
                 and all(sum(yy*(p+(q-p)*x) for yy,p,q in zip(y,b0,b1))<=target(x) for x in(lo,hi)))
    for tr in range(8):
        # bounds at both ends must hold for the same dual vector
        rows=[-Af.T]; rhs=list(-np.array(c,float))
        for x in(lo,hi): rows.append(np.array([[float(p+(q-p)*x) for p,q in zip(b0,b1)]])); rhs.append(float(target(x)))
        w=np.ones(len(b0)) if tr==0 else rng.uniform(.2,1,len(b0))
        r=linprog(w,A_ub=np.vstack(rows),b_ub=rhs,bounds=(0,None),method='highs')
        if r.status: break
        for D in(60,1000,10**5,10**7):
            if ok([F(float(v)).limit_denominator(D) if v>1e-11 else F(0) for v in r.x]): return [(lo,hi)]
    if depth>=8: return None
    L=cover(pt,lo,mid,depth+1); R=cover(pt,mid,hi,depth+1) if L else None
    return L+R if L and R else None
def positive(poly,lo,hi=None):
    """poly > 0 on [lo,hi] (hi None = infinity), exact"""
    y=poly.gens[0]; big=hi if hi is not None else sp.oo
    return poly.eval(lo)>0 and (poly.count_roots(lo,big)==0) and (poly.LC()>0 if hi is None else True)
if __name__=='__main__':
    byhand={canon(v):k for k,v in P.items()}
    for lo,hi,skip in((F(4,3),F(5,3),{'P1','P4','P6','P11'}),(F(5,3),F(2),{'P1','P3','P4','P6'})):
        good=0;fail=[];pieces=0
        for pt in patterns(4):
            nm=byhand.get(canon(pt))
            if nm in skip: continue
            r=cover(pt,lo,hi)
            if r: good+=1; pieces+=len(r)
            else: fail.append(nm or pt)
        print(f'Part A on [{lo},{hi}]: {good} classes certified ({pieces} pieces), not certified: {fail}; by hand or open: {sorted(skip)}',flush=True)
    a,y=sp.symbols('a y'); R=sp.Rational; r2=1+a**2; res={}
    sq=lambda L2,Rr:sp.Poly(sp.expand(sp.numer(sp.together(L2-Rr))),a)   # L^2 - R^2 with positive denominators
    e=R(1,16); m=R(4,5)
    res['b=a<=1']=positive(sq((1+a)**4,r2*(1+(1+m)*a-e)**2),0,1)
    res['b=a>=1']=positive(sq(4*a**2*(1+a)**2,r2*(2*a+m-e)**2),1)
    res['b=1/a, a>=1']=positive(sq(r2*(1+a)**2,(a*(1+a-e)+m)**2),1)
    res['b=1, a>=1']=positive(sq((1+a)**4,r2*(1+a+m-e)**2),1)
    C=(1-y**2)/(1+y**2); S=2*y/(1+y**2); u=C+S; v=C-S; top=R(5,12)          # sqrt2-1 < 5/12
    g1=sp.together((u+1/u)/2-C*y-R(3,4)); w=(u-1)/C; g2=sp.together((1/u+(1-w)*v+w*u)/2-R(3,4))
    for nm,g in(('end, v>=0',g1),('end, v<0',g2)):
        num,den=[sp.Poly(sp.expand(z),y) for z in sp.fraction(sp.cancel(g))]
        s=sp.sign(den.eval(0)); den=den*s; num=num*s
        res[nm]=positive(num,0,top) and positive(den,0,top)
    print('Part B:',res)
