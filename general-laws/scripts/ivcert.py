"""Rigorous sign certificate for rational series N(z;h)/M(z;h), h in a small box, via the dominant root.
Intervals: integers scaled by 2^SH with outward rounding. Facts used: if rr is a zero of M, M=(1-z/rr)E, then [z^n]N/M = rr^-n * (partial sum of N/E at rr)."""
import itertools,sys
from fractions import Fraction as F
SH=160; ONE=1<<SH
class I:
    __slots__=('a','b')
    def __init__(s,a,b=None): s.a=a; s.b=a if b is None else b
    def __add__(s,o): return I(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return I(s.a-o.b,s.b-o.a)
    def __neg__(s): return I(-s.b,-s.a)
    def __mul__(s,o):
        p=(s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b); return I(min(p)>>SH,-((-max(p))>>SH))
    def inv(s):
        assert s.a>0 or s.b<0; N=1<<(2*SH); return I(N//s.b,-((-N)//s.a))
    def mag(s): return max(abs(s.a),abs(s.b))
    def f(s): return (s.a/ONE,s.b/ONE)
def fr(x): x=F(x); return I((x.numerator<<SH)//x.denominator,-((-(x.numerator<<SH))//x.denominator))
Z=I(0); U=I(ONE)
# polynomials in z whose coefficients are integer polynomials in h (dict (i,j)->c for z^i h^j)
def pm(p,q):
    r={}
    for (a,b),c in p.items():
        for (d,e),g in q.items(): r[a+d,b+e]=r.get((a+d,b+e),0)+c*g
    return {k:v for k,v in r.items() if v}
def pa(*t):
    r={}
    for s,p in t:
        for k,v in p.items(): r[k]=r.get(k,0)+s*v
    return {k:v for k,v in r.items() if v}
def binpow(i,j):  # h^i (1-h)^j
    r={(0,i):1}
    for _ in range(j): r=pm(r,{(0,0):1,(0,1):-1})
    return r
def ov(x,y):
    l=len(x); r={}
    for j in range(1,l):
        if x[j:]==y[:l-j]: w=y[l-j:]; r=pa((1,r),(1,pm({(j,0):1},binpow(w.count('0'),w.count('1')))))
    return r
def series(A,B):
    """numerators/denominators: F, F_A, R/T, J/D, J'/D (all reduced by hand where obvious)"""
    l=len(A); a,b,u,v=ov(A,A),ov(B,B),ov(A,B),ov(B,A); o={(0,0):1}; S=pm({(l,0):1},binpow(A.count('0'),A.count('1'))); L={(0,0):1,(1,0):-1}; ab,uv=pm(a,b),pm(u,v)
    R=pa((1,o),(1,a),(1,b),(-1,u),(-1,v)); P=pa((1,a),(1,ab),(-1,uv)); Pb=pa((1,b),(1,ab),(-1,uv)); G=pa((1,o),(1,a),(1,b),(2,ab),(-2,uv)); D=pa((1,pm(L,pa((1,o),(1,a),(1,b),(1,ab),(-1,uv)))),(1,S),(1,pm(S,R)))
    DU=pa((1,pm(L,P)),(1,pm(S,R))); DV=pa((1,pm(L,Pb)),(1,pm(S,R))); X1=pa((1,pm(L,u)),(1,S)); X2=pa((1,pm(L,v)),(1,S)); DT=pa((1,pm(D,D)),(-1,pm(X1,X2)),(-1,pm(DU,DV)))
    return {'F':(pa((1,pm(G,D)),(-2,pm(P,DV))),DT),'FA':(pa((1,pm(G,D)),(-2,pm(Pb,DU))),DT),'RT':(pm(R,D),DT),'JD':(pa((1,o),(-1,a),(1,b)),D),'JA':(pa((1,o),(1,a),(-1,b)),D)}
def ev(p,H):
    d=max(i for i,_ in p); e=max(j for _,j in p); pw=[U]
    for _ in range(e): pw.append(pw[-1]*H)
    r=[Z]*(d+1)
    for (i,j),c in p.items(): t=pw[j]; r[i]=r[i]+(I(c*t.a,c*t.b) if c>0 else I(c*t.b,c*t.a))
    return r
def val(p,x):
    s=Z
    for c in reversed(p): s=s*x+c
    return s
def root(M):  # interval containing a zero of M for every h in the box: sign change between lo and hi
    lo,hi=F(1),None; x=F(1); st=F(1,512)
    while x<3:
        if val(M,fr(x)).b<0: hi=x; break
        if val(M,fr(x)).a>0: lo=x
        x+=st
    if hi is None: return None
    for _ in range(60):
        m=(lo+hi)/2; v=val(M,fr(m))
        if v.a>0: lo=m
        elif v.b<0: hi=m
        else: break
    # sharpen both ends separately
    a,b=lo,(lo+hi)/2
    for _ in range(50):
        m=(a+b)/2
        if val(M,fr(m)).a>0: a=m
        else: b=m
    c,d=(lo+hi)/2,hi
    for _ in range(50):
        m=(c+d)/2
        if val(M,fr(m)).b<0: d=m
        else: c=m
    return I(fr(a).a,fr(d).b)
def certify(N,M,h0,h1,K=90,info=False):
    H=I(fr(h0).a,fr(h1).b); M=ev(M,H); N=ev(N,H)
    while len(M)>1 and M[-1].a==0==M[-1].b: M.pop()
    rr=root(M)
    if rr is None: return False
    # weights at the root: m_i = M_i rr^i; E_j = sum_{i<=j} m_i  (E=M/(1-z/rr), scaled by rr^j), last one is 0
    w=U; m=[]; 
    for c in M: m.append(c*w); w=w*rr
    E=[];s=Z
    for c in m[:-1]: s=s+c; E.append(s)
    w=U; n=[]
    for c in N: n.append(c*w); w=w*rr
    dE=len(E)-1; c=[(x.a+x.b)//2 for x in E]; q=[ONE]   # fixed (point) approximate inverse of E at the centre of the box
    for k in range(1,K+1): q.append(-(sum(c[i]*q[k-i] for i in range(1,min(k,dE)+1))>>SH))
    tau=0                                               # E*q = 1+t ; tau = total mass of t (all degrees >= 0 allowed)
    for k in range(0,K+dE+1):
        t=Z
        for i in range(max(0,k-K),min(k,dE)+1): t=t+E[i]*I(q[k-i])
        if k==0: t=t-U
        tau+=t.mag()
    if tau*2>=ONE: return False
    p=[]
    for k in range(0,K+len(n)):
        t=Z
        for i in range(max(0,k-K),min(k,len(n)-1)+1): t=t+n[i]*I(q[k-i])
        p.append(t)
    # N/E = p/(1+t) = p - p t/(1+t): every partial sum differs from that of p by at most mass(p)*tau/(1-tau)
    mass=sum(x.mag() for x in p); err=mass*tau//(ONE-tau)+1; s=Z; lo=None
    for x in p:
        s=s+x; lo=s.a if lo is None else min(lo,s.a)
    return lo-err>0 if not info else (lo/ONE,s.f(),err/ONE,tau/ONE)
def cover(N,M,h0,h1,d):
    if certify(N,M,h0,h1): return [],1
    if d==0: return [(h0,h1)],0
    m=(h0+h1)/2; x=cover(N,M,h0,m,d-1); y=cover(N,M,m,h1,d-1); return x[0]+y[0],x[1]+y[1]
if __name__=='__main__':
    todo=[('0011','0101'),('0101','0110'),('0101','1001'),('0110','1001'),('01001','01010'),('01010','10001'),('01010','10010')]
    for A,B in todo:
        lo,hi=(F(3,10),F(7,10)) if len(A)==4 else (F(2,5),F(18,25)); s=series(A,B)
        for k,(N,M) in s.items():
            bad=[];n=0
            for i in range(16):
                x=cover(N,M,lo+(hi-lo)*i/16,lo+(hi-lo)*(i+1)/16,7); bad+=x[0]; n+=x[1]
            print(A,B,k,'boxes',n,'uncertified',len(bad),(float(bad[0][0]),float(bad[-1][1])) if bad else '',flush=True)
