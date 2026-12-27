"""Exact check of the one-variable inequalities behind the lemmas on tilted squares (PROOF.md, section 7A).
With T = tan(t/2) in [0,1] every inequality is  p(T)/q(T) >= 0  with q > 0 and rational coefficients. Real roots are counted exactly
(Sturm), so nothing here is numerical. Needs sympy."""
import sympy as sp
from sympy import Rational as Q
T=sp.symbols('T');D=1+T**2;c=(1-T**2)/D;m=2*T/D;u=sp.together(c+m);be=1-1/u;bud=(u-1)**2/(2*u)
bad=[];count=0
def pos(expr,name,lo=Q(0),hi=Q(1),fac=1):
    """expr*fac >= 0 on [lo,hi], where fac > 0 inside"""
    global count
    count+=1
    n,d=sp.fraction(sp.cancel(sp.together(expr*fac)));n=sp.Poly(n,T);d=sp.Poly(d,T)
    mid=(lo+hi)/2
    ok=True
    for P in(d,):
        for e in(lo,hi):
            while P.eval(e)==0:P=sp.quo(P,sp.Poly(T-e,T))
        ok&=P.count_roots(lo,hi)==0
    s=1 if d.eval(mid)>0 else -1;P=n*s
    if P.is_zero:return True
    for e,sg in((lo,1),(hi,-1)):
        while P.eval(e)==0:P=sp.quo(P,sp.Poly(sg*(T-e),T))
    sq=P
    # remove squares (double roots do not change the sign)
    cst,fs=P.factor_list();R=sp.Poly(cst,T)
    for f,k in fs:
        if k%2:R=R*f
    ok&=R.count_roots(lo,hi)==0 and R.eval(mid)>0
    if not ok:bad.append(name);print('FAILS',name)
    return ok
z=m/c      # break point of rho(z) = |c+zm|+|zc-m|, where rho = 1/c
PR=[('.02','.0201'),('.05','.0501'),('.1','.1002'),('.2','.2028'),('.3','.358'),('.35','.4882'),('.4','.72'),('.45','1.363')]
CV=[('0',[('0','0'),('.2','.0204'),('.5','.078'),('1','.1961')]),('.1',[('.1','0'),('.3','.0159'),('.75','.0969')]),('.2',[('.2','0'),('.5','.0256'),('1','.1159')]),('.4',[('.4','0'),('.75','.0254')])]
LAM=[('0','1'),('.5','2'),('1','3'),('1.5','4'),('2','6.3'),('3','12.4')]
SF=[('.1','.1','1.7','.046','.051'),('.2','.2','1.5','.103','.102'),('1/3','1/3','1.2','.15','.172'),('1/3','1/3','1.7','.34','.172'),('.5','1/3','1.2','.27','.172'),('.1','1/3','1.7','.046','.172'),('.2','1/3','4/3','.075','.172')]
K3=[('.06','1/3'),('.075','.42'),('.092','.5'),('.125','2/3'),('.16','.8')]
CI=[('.2','.2088'),('.35','.4084'),('.45','.6268')]
def bracket(expr,lo=Q(0),hi=Q(1),tol=Q(1,10**5)):
    """rational r1 < root < r2 for the single sign change of expr on (lo,hi)"""
    f=sp.Poly(sp.fraction(sp.cancel(sp.together(expr)))[0],T);rs=[r for r in f.intervals(eps=tol,inf=lo,sup=hi)]
    return [(max(lo,Q(a)-tol),min(hi,Q(b)+tol)) for (a,b),_ in rs]
def main():
    q45=sp.Rational(41422,100000)       # a little more than tan(22.5 deg): t in [0, 45 deg] and a bit
    for e,ze in PR:
        e,ze=Q(e),Q(ze);pos(1/(2*c)-e*m/c-Q(1,2)+ze*be,f'pair {e}',fac=c)
    for dl,L in CV:
        dl=Q(dl);(r1,r2),=bracket((c-m)/2-dl,hi=q45+Q(1,1000)) if dl>0 else [(q45,q45)]
        for ka,nu in L:
            ka,nu=Q(ka),Q(nu)
            pos((Q(1,2)+dl*m)/c-Q(1,2)-ka*be+nu,f'cover {dl} {ka}',0,min(r2,q45))
            if r1<q45:pos(u/2-Q(1,2)-ka*be+nu,f'cover vertex {dl} {ka}',r1,q45)
    for la,mu in LAM:
        L=Q(la)+Q(1,2);mu=Q(mu);r=L*be-mu*bud
        pos(u-1-bud,'shift 0');pos((1/c+u)/2-1-bud-z*r,f'shift i {la}',fac=c);pos(u/2-r,f'shift slope {la}')
        pos(u-1-L*be/mu,f'shift ii0 {la}');pos((1/c+u)/2-1-L*be/mu,f'shift ii {la}',fac=c)
    q=c/m                                # break point of rho(-q), where rho = 1/m
    half=bracket(c/m-Q(1,2))[0]           # c/m = 1/2
    def kind1(w,R,rhs,name):              # rho(-q)/2 + q(u/2-w) - R min(q/4,q^2/2) >= u/2 - rhs
        pos(rhs,name+' q=0')
        hq=Q(1,2);b=[(Q(0),half[1],(c-m*hq)),(half[0],Q(1),(m*hq-c))]
        for lo,hi,a in b:pos((a+c*hq+m)/2+hq*(u/2-w)-R/8-u/2+rhs,name+' q=1/2',lo,hi)
        pos(1/(2*m)+q*(u/2-w)-R*q/4-u/2+rhs,name+' q=c/m large',0,half[1],fac=m)
        pos(1/(2*m)+q*(u/2-w)-R*q**2/2-u/2+rhs,name+' q=c/m small',half[0],1,fac=m)
        pos(u-w-R/4,name+' slope')
    kind1(Q(1,3),Q('1.7'),(u-1)/2,'S kind 1')
    pos((u-1)/2*u-(m/c)*(Q('.45')*u-m**2),'S kind 2',fac=c)
    for wc,kc,R,lw,lk in SF:
        wc,kc,R,lw,lk=map(Q,(wc,kc,R,lw,lk))
        for w in(Q(0),wc):kind1(w,R,bud+lw*w,f'T kind 1 {wc} {R} w={w}')
        pos((bud+lk*kc)*u-(m/c)*(kc*u-m**2),f'T kind 2 {kc} {lk}',fac=c)
    for ka,E in K3:
        ka,E=Q(ka),Q(E);pos(ka*E-(1-1/u)+(m/c)*(u-1+1/u-E),f'three {E}',0,q45)
    pos(Q('.27')-(u-1)/(u**2-u+1),'three .27')
    for e,sl in CI:
        e,sl=Q(e),Q(sl);x=Q(1,2)-sl*e;ok=x<=0 or x*x<=Q(1,4)-e*e
        if not ok:bad.append(f'circle {e}')
    print('inequalities',count,'failed',len(bad),bad)
if __name__=='__main__':main()
