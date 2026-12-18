"""Rigorous: first order Taylor models in d=h-h0, |d|<=w.  x = c0 + c1*(d/w) + [-e,e], integers scaled by 2^SH, every rounding added to e."""
import sys
from fractions import Fraction as F
from ivcert import series
SH=150; ONE=1<<SH
class T:
    __slots__=('c','d','e')
    def __init__(s,c,d=0,e=0): s.c=c; s.d=d; s.e=e
    def __add__(s,o): return T(s.c+o.c,s.d+o.d,s.e+o.e)
    def __sub__(s,o): return T(s.c-o.c,s.d-o.d,s.e+o.e)
    def __mul__(s,o):
        e=abs(s.d*o.d)+(abs(s.c)+abs(s.d))*o.e+(abs(o.c)+abs(o.d))*s.e+s.e*o.e
        return T((s.c*o.c)>>SH,(s.c*o.d+s.d*o.c)>>SH,(e>>SH)+4)
    def lo(s): return s.c-abs(s.d)-s.e
    def hi(s): return s.c+abs(s.d)+s.e
    def mag(s): return abs(s.c)+abs(s.d)+s.e
def K_(x): x=F(x); return (x.numerator<<SH)//x.denominator
def ev(p,H):
    d=max(i for i,_ in p); e=max(j for _,j in p); pw=[T(ONE)]
    for _ in range(e): pw.append(pw[-1]*H)
    r=[T(0) for _ in range(d+1)]
    for (i,j),c in p.items(): t=pw[j]; r[i]=r[i]+T(c*t.c,c*t.d,abs(c)*t.e)
    while len(r)>1 and r[-1].mag()==0: r.pop()
    return r
def val(p,x):
    s=T(0)
    for c in reversed(p): s=s*x+c
    return s
def certify(N,M,h0,w,K=90,info=False):
    H=T(K_(h0),K_(w),2); M=ev(M,H); N=ev(N,H)
    # smallest zero above 1: float scan at the centre, then Newton, then rigorous sign change of M on both sides for all d
    fc=[x.c/ONE for x in M]; fd=[x.d/ONE for x in M]; f=lambda x:sum(c*x**i for i,c in enumerate(fc)); x=1.0
    while f(x)>0 and x<3: x+=1/1024
    if x>=3: return False
    a,b=x-1/1024,x
    for _ in range(60):
        m=(a+b)/2
        if f(m)>0: a=m
        else: b=m
    r0=F(a)
    df=sum(i*c*a**(i-1) for i,c in enumerate(fc) if i); 
    R0=K_(r0)
    for _ in range(4): R0-=(val([T(x.c) for x in M],T(R0)).c*ONE)//K_(df)   # refine centre
    r1=K_(-sum(c*a**i for i,c in enumerate(fd))/df)
    e=val(M,T(R0,r1)).mag(); rho=int(e/abs(df)*1.5)+16
    for _ in range(12):
        if val(M,T(R0-rho,r1)).lo()>0 and val(M,T(R0+rho,r1)).hi()<0: break
        rho=rho*2
    else: return False
    rr=T(R0,r1,rho)
    p=T(ONE); m=[]
    for c in M: m.append(c*p); p=p*rr
    E=[];s=T(0)
    for c in m[:-1]: s=s+c; E.append(s)
    p=T(ONE); n=[]
    for c in N: n.append(c*p); p=p*rr
    dE=len(E)-1; q=[T(ONE)]
    for k in range(1,K+1):
        c=d=0
        for i in range(1,min(k,dE)+1): c-=E[i].c*q[k-i].c; d-=E[i].c*q[k-i].d+E[i].d*q[k-i].c
        q.append(T(c>>SH,d>>SH))      # any fixed linear function of d is allowed here
    tau=0
    for k in range(0,K+dE+1):
        t=T(-ONE) if k==0 else T(0)
        for i in range(max(0,k-K),min(k,dE)+1): t=t+E[i]*q[k-i]
        tau+=t.mag()
    if tau*2>=ONE: return False
    P=[]
    for k in range(0,K+len(n)):
        t=T(0)
        for i in range(max(0,k-K),min(k,len(n)-1)+1): t=t+n[i]*q[k-i]
        P.append(t)
    mass=sum(x.mag() for x in P); err=mass*tau//(ONE-tau)+1; s=T(0); lo=None
    for x in P: s=s+x; lo=s.lo() if lo is None else min(lo,s.lo())
    return lo-err>0 if not info else (round(lo/ONE,4),err/ONE,tau/ONE)
def cover(N,M,a,b,d):
    if certify(N,M,(a+b)/2,(b-a)/2): return [],1
    if d==0: return [(a,b)],0
    m=(a+b)/2; x=cover(N,M,a,m,d-1); y=cover(N,M,m,b,d-1); return x[0]+y[0],x[1]+y[1]
def job(a):
    A,B,k,lo,hi,d=a; N,M=series(A,B)[k]; x=cover(N,M,lo,hi,d); return (A,B,k),x
if __name__=='__main__':
    for A,B in (('0101','0110'),('0011','0101'),('01001','01010')):
        for k,(N,M) in series(A,B).items(): print(A,B,k,[(w,certify(N,M,F(1,2),F(1,w),info=True)) for w in (20000,4000,1000,400,200)],flush=True)
