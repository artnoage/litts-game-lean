"""Rigorous check of lengths 4..8, pattern by pattern.  Integers scaled by 2^64, every product/quotient rounded outward (U up, D down).
Letters: T=0, others 1,2,.. up to renaming.  A product of m letters != T with multiplicities m_i is <= h^m prod (m_i/m)^m_i."""
import sys,math,itertools
from fractions import Fraction as F
from multiprocessing import Pool
B=64; ONE=1<<B
def U(a,b): return -((-a*b)>>B)
def D(a,b): return (a*b)>>B
def Uq(a,b): return -((-a<<B)//b)
def fu(x): return -((-x.numerator<<B)//x.denominator)
def fd(x): return (x.numerator<<B)//x.denominator
def words(n):
    def rec(w,m):
        if len(w)==n:
            if w[-1]: yield tuple(w)
            return
        for c in range(m+2): yield from rec(w+[c],max(m,c))
    yield from rec([1],1)
def mono(w):
    c=[w.count(x) for x in set(w) if x]; s=sum(c); q=F(1)
    for a in c: q*=F(a,s)**a
    return s,w.count(0),q,tuple(sorted((x,w.count(x)) for x in set(w) if x))
def pats(l):
    """x_PQ straight from the two definitions of type: compare the words themselves"""
    out={}; tot=0
    for n0 in range(2,l):
        for Y in words(n0):
            for i in range(1,l-n0+1):
                for al in range(l-n0-i+1):
                    be=l-n0-i-al; A=(0,)*(i+al)+Y+(0,)*be; Bw=(0,)*al+Y+(0,)*(be+i); tot+=1
                    ov=lambda P,Q,j: P[j:]==Q[:l-j]       # Q occurs j letters after P
                    a={d for d in range(1,l) if ov(A,A,d)}; b={d for d in range(1,l) if ov(Bw,Bw,d)}
                    uu={j-i for j in range(1,l) if ov(A,Bw,j)}-{0}; vv={j+i for j in range(1,l) if ov(Bw,A,j)}
                    assert i in {j for j in range(1,l) if ov(A,Bw,j)} and all(d>0 for d in uu)
                    X={'22':a&b,'21':a-b,'12':b-a}; X['11']={d for d in range(1,l) if d in uu}-a-b
                    # shifts d in [l-i,l) do not occur in u; they are gap shifts: type 11 iff not in a,b
                    for d in range(max(1,l-i),l):
                        if d not in a and d not in b: X['11'].add(d)
                    # new letters of a core shift d : last d letters of Y (d<n0), else gap of T's then Y
                    wt=lambda d: mono(Y[n0-d:] if d<n0 else (0,)*(d-n0)+Y)
                    # cross-check v:  {j+i} = X22 inside [1,l) plus all of [l,l+i)
                    assert vv=={d for d in X['22'] if d>i}|set(range(l,l+i)) and all(d>i for d in X['22'])
                    XX={k:tuple((d,)+wt(d) for d in sorted(v)) for k,v in X.items()}
                    v=tuple(sorted([(d-i,m,k-i,q,s) for d,m,k,q,s in XX['22']]+[(d-i,)+(lambda m:(m[0],m[1]-i,m[2],m[3]))(mono((0,)*(d-n0)+Y)) for d in range(l,l+i)]))
                    for d,m,k,q,s in v: assert k>=0 and d>=1
                    if XX['12']==XX['21']: continue                   # a=b
                    if [x[1:] for x in XX['12']]==[x[1:] for x in XX['21']] and [x[0] for x in XX['12']]==[x[0] for x in XX['21']]: continue
                    key=(i,XX['11'],XX['12'],XX['21'],XX['22'],v,mono(A)); out.setdefault(key,(A,n0,al,be))
    return out,tot
def cell(key,info,l,a,b):
    i,x11,x12,x21,x22,v,pi=key; h,t,tl=fu(b),fu(1-a),fd(1-b)
    def pw(x,n,f):
        p=[ONE]
        for _ in range(n): p.append(f(p[-1],x))
        return p
    hp,tp,tlp=pw(h,l,U),pw(t,2*l,U),pw(tl,l,D)
    mon=lambda s,k,q,dh=0: U(U(hp[s-dh],tp[k]),fu(q))
    P,Ph=mon(*pi[:3]),mon(*pi[:3],1)
    h_f,t_f=float(b),float(1-a)
    def solve(c):   # c>=Y scaled; r>=1+2Y pi r^l
        r=1.; p=2*float(c)/ONE*P/ONE
        for _ in range(500):
            r=1+p*r**l
            if r>1.6: return None
        r=int(r*(1+1e-10)*ONE); rp=pw(r,2*l,U)
        return (rp if r>=ONE+2*U(U(c,P),rp[l]) else None)
    sl=sum(tlp[:i])             # lower bound of (1-t^i)/h
    Y=ONE if i>1 else max(ONE//50,U(h,ONE*21//20))
    for _ in range(80):
        rp=solve(Y)
        if rp is None: return None
        ev=lambda q,dh=0: sum(U(mon(m,k,c,dh),rp[d]) for d,m,k,c,_ in q)
        X11,X12,X21,X22,V=map(ev,(x11,x12,x21,x22,v)); pr=2*U(X12,X21); be=2*U(X11,X22); al=X12+X21+pr
        if be>=ONE: return None
        M=Uq(ONE,ONE-be); dn=ONE-be-U(U(al,al),M)
        if dn<=0 or U(al,M)>ONE: return None
        C=Uq(ONE,dn); K=U(U(al,C),M)
        S=min(U(rp[i],ONE-tlp[i]),sum(U(U(h,tp[j]),rp[j+1]) for j in range(i))); et=max(S-ONE,0)
        Yn=U(S,ONE+U(K,V+pr)+U(C,be))+U(U(K,ONE+et),X11)+U(U(et,C),X11)
        if Yn<=Y: break
        Y=Yn+(Yn>>11)
    else: return None
    d=2*U(U(U(Y,rp[l]),U(t,rp[l-1])),Ph)
    if d>=ONE: return None
    sh=D(ONE-d,sl); g=ONE+2*X11
    c={'J':U(M,al+max(X12,X21)),'R<i':U(C,V+pr)+U(U(K,X22),g) if i>1 else 0}
    prh=2*U(ev(x12,1),X21)
    c['R']=Uq(U(C,ev(v,1)+prh)+U(U(K,ev(x22,1)),g)+U(U(C,U(tp[i],rp[i])),ev(x11,1)),sh) if sh>0 else 9*ONE
    c['G']=2*U(U(Ph,rp[l]),U(sum(U(tp[j],rp[j]) for j in range(i)) and S,ONE+U(C,X11+be)+U(K,V+pr)))   # 2 pi r^l sig(r) <= 2 (pi/h) r^l S
    if max(c.values())>=ONE:
        # i=1, Y0=X T^g X (S22, k'=1): split argument of Section 7.5, inequality divided by h^2 for small n
        A,n0,a_,b_=info; Yw=A[i+a_:i+a_+n0]; mu=max(a_,b_); g_=n0-2
        if i==1 and Yw[0]==Yw[-1] and not any(Yw[1:-1]) and g_>=mu+1:
            c1=ONE*6//5; Yc=U(c1,h); rp=solve(Yc)
            if rp is None: return None
            k=U(hp[1],tp[g_+mu]); alp=U(k,rp[l-1]); CC=Uq(ONE,ONE-U(alp,alp)); KK=U(alp,CC); vb=U(U(h,tp[g_-1]),rp[g_])+alp
            d=2*U(U(Yc,P),U(rp[l],U(t,rp[l-1])))
            c={'s Y':Uq(U(rp[1],ONE+U(KK,vb)),c1),'s J':2*alp,'s n<N':2*U(U(U(c1,Ph),rp[l]),t+rp[g_-1]),
               's n>=N':Uq(U(U(tp[g_-1],rp[g_]),U(h,h))+U(U(U(h,tp[g_]),rp[g_+1]),U(tp[g_-1],rp[g_]))+U(Uq(alp,ONE-alp),U(tp[g_-1],rp[g_]))+U(CC,alp),ONE-d)}
    return c
def job(a):
    key,info,l,N=a; st=[(F(k,N),F(k+1,N),0) for k in range(N)]; bad=[]; mx={}; n=0; cov=F(0)
    while st:
        x,y,dep=st.pop(); c=cell(key,info,l,x,y)
        if c is None or max(c.values())>=ONE:
            if dep<11 and len(bad)<5: m=(x+y)/2; st+=[(x,m,dep+1),(m,y,dep+1)]
            else: bad.append((float(x),float(y),None if c is None else {k:v/ONE for k,v in c.items()}))
            continue
        n+=1; cov+=y-x
        for k,v in c.items(): mx[k]=max(mx.get(k,0),v/ONE)
    return info,n,cov==1,bad,mx
if __name__=='__main__':
    for l in map(int,sys.argv[1].split(',')):
        p,tot=pats(l); F_=[]; mx={}; n=0
        with Pool(10) as P:
            for info,k,ok,bad,m in P.imap_unordered(job,[(key,inf,l,40) for key,inf in p.items()],chunksize=4):
                n+=k
                if not ok: F_.append((info,bad[:2]))
                for a,b in m.items(): mx[a]=max(mx.get(a,0),b)
        print('l',l,'slide patterns',tot,'classes a!=b',len(p),'cells',n,'ALL (0,1) OK' if not F_ else 'FAIL %d'%len(F_),F_[:5],{k:round(v,4) for k,v in mx.items()},flush=True)
