"""Computes the table `rows` of lean/Stanley/Cover5.lean and compares it with the file.
Each pair of five squares gets an axis and a direction (4^10 cases). The search splits one pair at a time and stops as soon as
one of the fourteen graphs PATS occurs; cases that differ by renumbering or reflecting are done once."""
import itertools, os, re, sys
from functools import lru_cache
# (edges on the x-axis, edges on the y-axis); (a, b) means that a comes before b
PATS = [
    ([(0, 1), (1, 2), (2, 3), (3, 4)], []),
    ([(0, 2), (1, 2), (2, 3), (3, 4)], [(0, 1)]),
    ([(1, 2), (2, 3), (3, 4)], [(0, 2)]),
    ([(1, 3), (3, 4)], [(0, 1), (1, 2)]),
    ([(2, 3), (3, 4)], [(0, 3), (1, 0)]),
    ([], [(0, 4), (1, 2), (3, 0)]),
    ([(2, 3), (3, 4)], [(1, 3), (3, 0)]),
    ([], [(0, 1), (1, 2), (2, 3)]),
    ([(0, 4), (1, 0), (1, 3), (2, 0), (2, 3), (3, 4)], [(0, 3), (1, 2)]),
    ([(0, 4), (1, 0), (1, 3), (2, 3), (3, 4)], [(0, 2), (0, 3), (1, 2)]),
    ([(1, 3), (2, 3), (3, 0), (3, 4)], [(0, 4), (1, 2)]),
    ([(1, 3), (2, 3), (3, 4)], [(0, 3), (0, 4), (1, 2)]),
    ([(0, 1), (1, 4), (2, 3), (3, 4)], [(0, 2), (0, 3), (1, 2), (1, 3)]),
    ([(2, 3), (3, 4)], [(0, 3), (0, 4), (1, 2), (1, 3)]),
]
P = PATS
def bit(ax,a,b): return 1<<(25*ax+5*a+b)
inst={}
for k,(X,Y) in enumerate(P):
    for s in itertools.permutations(range(5)):
        for fx in(0,1):
            for fy in(0,1):
                m=0
                for a,b in X: m|=bit(0,s[b],s[a]) if fx else bit(0,s[a],s[b])
                for a,b in Y: m|=bit(1,s[b],s[a]) if fy else bit(1,s[a],s[b])
                inst.setdefault(m,(k,s,fx,fy))
def opts(a,b): return [bit(0,a,b),bit(0,b,a),bit(1,a,b),bit(1,b,a)]
pairs=list(itertools.combinations(range(5),2))
sys.setrecursionlimit(10000)
G=[]
for s in itertools.permutations(range(5)):
    for fx in(0,1):
        for fy in(0,1):
            t=[0]*50
            for a in range(5):
                for b in range(5):
                    t[5*a+b]=5*s[b]+s[a] if fx else 5*s[a]+s[b]
                    t[25+5*a+b]=25+(5*s[b]+s[a] if fy else 5*s[a]+s[b])
            G.append((t,s,fx,fy))
def app(t,m):
    r=0;i=0
    while m:
        if m&1:r|=1<<t[i]
        m>>=1;i+=1
    return r
@lru_cache(None)
def canon(m): return min((app(g[0],m),i) for i,g in enumerate(G))
AL=[m for m in inst]
nd={}
def go(m):
    if m in nd:return
    if any(c&~m==0 for c in AL): nd[m]=None;return
    nd[m]=0
    left=[p for p in pairs if not m&sum(opts(*p))]
    cands=[c&~m for c in AL if all(not(c&o and not m&o) or m&sum(opts(*p))==0 for p in pairs for o in opts(*p))]
    w={}
    for c in cands:
        t=4.0**-bin(c).count('1');x=c
        while x:
            l=x&-x;w[l]=w.get(l,0)+t;x^=l
    best=max(left,key=lambda p:sum(w.get(o,0) for o in opts(*p)))
    nd[m]=best
    for o in opts(*best): go(canon(m|o)[0])
go(0)
perms=list(itertools.permutations(range(5)))
bits=lambda m:[i for i in range(50) if m>>i&1]
patm=[sum(bit(0,a,b) for a,b in X)|sum(bit(1,a,b) for a,b in Y) for X,Y in P]
ip={s:i for i,s in enumerate(perms)}
inner=sorted([m for m in nd if nd[m]],key=lambda m:-bin(m).count('1'))
idx={m:14+i for i,m in enumerate(inner)}
def mv(e,s,fx,fy):
    a,b=e//5%5,e%5
    if e<25: return 5*s[b]+s[a] if fx else 5*s[a]+s[b]
    return 25+(5*s[b]+s[a] if fy else 5*s[a]+s[b])
rows=[]
for m in inner:
    a,b=nd[m];cs=[]
    for o in [bit(0,a,b),bit(0,b,a),bit(1,a,b),bit(1,b,a)]:
        f=m|o;hit=next(((k,s,x,y) for c,(k,s,x,y) in inst.items() if c&~f==0),None)
        if hit:
            k,s,x,y=hit;w=4*ip[s]+2*x+y;j=k;src=patm[k]
        else:
            cm=canon(f)[0]; j=idx[cm]
            assert j<14+len(rows)
            g=next(g for g in G if app(g[0],cm)==f); w=4*ip[g[1]]+2*g[2]+g[3];src=cm
            s,x,y=g[1:]
        assert all(f>>mv(e,s,x,y)&1 for e in bits(src))
        cs.append(j*480+w)
    rows.append(f"({bits(m)}, {a}, {b}, {cs})")
base=[bits(m) for m in patm]

txt = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'Stanley', 'Cover5.lean')).read()
body = txt.split('def rows : List Row := [')[1].split('def at')[0].strip().rstrip(']')
print('graphs in the table:', len(rows), ' same as Cover5.lean:', re.sub(r'\s', '', body) == re.sub(r'\s', '', ','.join(rows)).rstrip(']'))
