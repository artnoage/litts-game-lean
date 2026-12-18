"""Rigorous uniform part: one run per length l (l given), or one run for ALL lengths l >= L (tail).  Fractions, every operation result rounded outward to 2^-70.
Cell h in [a,b], t in [1-b,1-a]; every quantity below is an upper bound, increasing in (h,t), taken at (b,1-a); y >= r^l for every l >= L0.
Conditions: Y (upper partial sums of Psi/G0), J, R<i, R, and (not needed, Lemma P) G with the term K(v+pr) included.
PROOFS OF THE CLASS BOUNDS (sums at z=1; h=1-t, k=kappa t^mu/h, mu=max(al,be), e=min(al,be); "letter" = letter != T)
P0. (m+1)h t^m <= h(1+..+t^m) <= 1;  m h t^m <= (m/(m+1))^(m+1) < 1/e;  m h t^(2m) < 1/(2e);  (m+1)/2 h t^(2m) <= 4/27 (m=1 is the worst).
P1. Gap part: v_gap - x22_gap = k z^(n0+mu-1) s exactly, v_gap = (kappa/h)(t^mu-t^(mu+e+i)); x11_gap <= k s; (1-t^(e+i))/(1-t^i) <= 1+e/i.
P2. c_d'/c_d for consecutive borders O > O' is the weight of the last |O|-|O'| letters of O; they are all equal only if O is constant.
    So the factor is <= 1/4, and <= h max(t,h/4) (one T, or two different letters).  From a nonconstant O to X^m, then X^(m-1),..: total factor
    <= p^m(1-p)(1+..+p^(m-1)) = p^m(1-p^m) <= 1/4, and divided by h <= p^(m-1)(1-p^m) <= 2/(3 sqrt 3) for m>=2.  Hence sums <= (4/3)*first, the rest
    <= first/3, rest/h <= W*first.  If X^m (m>=2) is the first COUNTED border but a nonconstant O exists: first <= c_O p^m(1-p), same bounds.
P3. pr = 2 x12 x21: the gap part is on one side only.  First shift (1,1): <= 2(D/6)^2; first (1,2): 2(c+x)(c/3-x) <= 2c^2/3.  Mixed term 2*ov*gap.
P4. S0: mu>=1, e<=mu-1, kappa/h<=h.  x11 != 0 forces i>mu-e, i>=2.  S12: g>=mu: k<=h t^(g+mu).  S11: i>g-e, so i>=mu-e+1>=2, 1+e/i<=(mu+1)/2;
    the first overlap shift has degree g+1>=2 where s has at least two terms, s>=h(1+t).  k'>=2: kappa/h <= h^2 t^(2g).
P5. N2b, and N2a/N2at with >= 4 letters in Y0: a (2,2) shift gives a T-run >= max(al,be)+i in Y0, kappa <= h^4 t^(i+mu), so k<=h^3 t and
    v_gap/(1-t^i) <= h^3 t^(i+2mu)(1+e/i) <= h^2 t * (1+mu)h t^(2mu) <= max(h^3 t, 2*(4/27) h^2 t).
P6. N2a with exactly 3 letters (Y0 = X T^.. Z T^.. X, the only border is X, two different T-runs; a!=b gives mu>=1): kappa <= h^3 t^(2i+mu+e), NOT kappa/h<=h^3 t.
    v <= h^2 t^(i+mu+e)(1+t^(i+mu)(1-t^(e+i))) <= (5/4)h^2 t.   x12+x21 <= h^2 t^(4j)(1-t^j) <= (4/27) h^2 t^2, j=min(i,mu-e) (zero if mu=e).
    v/(1-t^i) <= h t + h^2 t^(3e+4)(1+e) <= (7/6) h t.   th <= h^2 t^4.   x11 <= th only: h t D W + h^3 t fails (about (4/27)h^2 for i h ~ 1).
P7. N2at: if al=be=0 then x12=x21=0, a=b; otherwise X^(m-1),.. are not counted.  v1 <= p^2 y with a letter or T y != X: <= 4/27, v1/h <= 1/4.
P8. S22, F=(1-w)^2 v_ov, om=(tr)^i, v1=p t^(g-i) r^(g+1-i), o=om v1.  Group j of F runs through o^(j-1)v1 * (1, 1-2om, (1-om)^2); groups do not interleave beyond one
    step because g+1>i.  So -v1 <= F_[n] <= v1 and F_[n] <= v1((1-om)^2+o) for n>=g+1.  H=F/G0: |H_[n]| <= v1/(1-al-be), so H_[n] <= F_[n]+(al+be)v1/(1-al-be).
    R/G0 = (1-w) - H - (1-w)k z^(n0+mu-1)s/G0 + (1-w)2x11x22/G0 - w x11/G0.
Condition (A) of the note (Psi/G0 >= 0) is not used in the proof of Lemma E: only the upper bound Y is.
"""
from fractions import Fraction as F
import math,sys
Q=1<<70
def u(x): return F(-((-x.numerator*Q)//x.denominator),Q)
def expu(x):
    assert 0<=x<1; s=F(1); p=F(1)
    for k in range(1,24): p=u(p*x/k); s+=p
    return s+2*p
C1=F(4,27); CE=F(36788,100000); CH=F(18394,100000); C3=F(38491,100000); C2=F(14816,100000)
# certificates of the constants: e > 2.71825 ; max x(1-x^2)=2/(3 sqrt 3)
assert CE*sum(F(1,math.factorial(k)) for k in range(12))>1 and 2*CH*sum(F(1,math.factorial(k)) for k in range(12))>1 and C3*C3*27>4 and C2>C1
def ctail(h,t,l):
    """N1t, sum of the weights of the constant borders X^m,..,X divided by h; |Y0|>=2m+1 and i>=1 give 2<=m<=(l-2)/2; unbounded m: max x(1-x^2)"""
    if l is None: return C3
    w=F(0)
    for m in range(2,(l-2)//2+1):
        G=sum(h**j for j in range(m)); w=max(w,t*h**(m-1)*G,h**m*F(m**m,(m+1)**(m+1))*G)
    return min(w,C3)
def classes(h,t,l=None):
    """(v,vs,sg,pr,x11,x22,wx); wx >= w x11/(1-t^i), vs >= v/(1-t^i)"""
    D=max(h*h*t,h*h/4); Dh=max(h*t,h/4); D3=max(h**3*t,C1*h**3); K3=max(h*h*t,C1*h*h); K3h=max(h*t,C1*h); K4=h**3*t; DT=h*h*t
    W=max(F(4,3)*max(t,h/4),C3); f=F(4,3); Kt=max(K4,F(27,256)*h**3); kv=max(h**3*t,2*C2*h*h*t); o=F(0); c={}
    c['S0']=(h*t,CE,h*t,o,h*t,h*t*t,h*t**3)
    a=h*t*t; c['S12.1']=(a,CH,h*t+a,o,a,a*t,a*t)
    if h*t<1: a=h*h*t**3; b=h*t/(1-h*t); c['S12.2']=(a,CH,b+a,o,a,a*t,a*t)
    a=h*t*t; th=t/(1+t)+a; c['S11.1']=(a,C2,a*t,o,h*t+a,a*t*t,t*t*th)
    a=h*h*t**3; b=h*t/(1-h*t); th=t/((1-h*t)*(1+t))+a; c['S11.2']=(a,C2*h*t,a*t,o,b+a,a*t*t,t*t*th)
    c['N2']=(h/4,F(1,4),h*t/4,o,h/4,h*t/4,t*h/4)
    c['N0']=(K3,K3h,K3*t,o,K3,K3*t,t*K3)
    c['N1x']=(K3,K3h,D/3+K3*t,D*D/18+2*D/3*K3*t,f*D+K3,K3*t,t*(f*Dh+K3))
    c['N1a']=(K3,K3h,f*DT+K3*t,2*DT*DT/3+2*f*DT*K3*t,h*DT*W+K3,K3*t,t*(DT*W+K3))
    c['N1t']=(Kt,Kt/h if h else o,DT+Kt*t,2*DT*Kt*t,ctail(h,t,l)*h+Kt,Kt*t,t*(ctail(h,t,l)+Kt))
    th=t*D*W+h**3*t; v=f*D+h**3*t; c['N2a']=(v,f*Dh+kv,t*D/3+h**3*t*t,(t*D/3)**2/2+2*t*D/3*h**3*t*t,th,t*v,t*th)   # x11 <= th (the note's h*t*D*W+h^3 t is false)
    v=C1+K4; c['N2at']=(v,F(1,4)+kv,h**3*t*t,o,K4,t*v,t*K4)
    v=f*D3+K4; vs=f*max(h*h*t,C1*h*h)+kv
    c['N2bx']=(v,vs,D/3+K4*t,D*D/18+2*D/3*K4*t,f*D+K4,t*v,t*(f*Dh+K4))
    c['N2ba']=(v,vs,f*DT+K4*t,2*DT*DT/3+2*f*DT*K4*t,h*DT*W+K4,t*v,t*(DT*W+K4))
    return c
def radius(lp,ph,h,c,l,tlo):
    """c>0 bounds Y. returns (R,e1,eta): R>=r^l, e1>=r^(l-1), 1+eta>=r^i(1-t^i) for all admissible i; r=1+2 Y pi r^l solved and verified"""
    if l is None:
        yf=1.0; lo=u(2*lp*c)
        for _ in range(300): yf=math.exp(min(5,float(lo)*yf))
        if yf>3: return None
        y=u(F(yf)*(1+F(1,10**9)))
        if lo*y>=1 or expu(u(lo*y))>y: return None
        return y,y,y-1
    p=2*c*ph*h; r=1.0
    for _ in range(400):
        r=1+float(p)*r**l
        if r>1.6: return None
    r=u(F(r)*(1+F(1,10**9))); pw=[F(1)]
    for _ in range(l): pw.append(u(pw[-1]*r))
    if r<1+p*pw[l]: return None
    eta=max(u(pw[i]*(1-tlo**i)) for i in range(1,l-2))-1      # i=l-2 forces |Y0|=2, al=be=0, a=b
    return pw[l],pw[l-1],max(eta,F(0))
def pis1(h,t,l):
    z=F((l-2)**(l-2),(l-1)**(l-1)); return F(0),u(max(h*t**(l-2),h**(l-3)*t*t,z*h**(l-2)*t))
def pis(h,t,L):
    """upper bounds, valid for all l>=L, of l*pi and pi/h (pi/h: each term decreasing in l)"""
    z=lambda l:F((l-2)**(l-2),(l-1)**(l-1))
    def sup(f,x):   # sup_{l>=L} l x^(l-2) * f ; unimodal, peak at l ~ x/(1-x)
        if x>=F(99,100): return None
        n=max(L,int(x/(1-x))+2); return max(f*l*u(x**(l-2)) for l in range(L,n+1))
    g=F(L,L-1)*F(L-2,L-1)**(L-2)           # l h t^(l-2) <= g for l>=L (decreasing in l)
    a=h*g; b=sup(h*h,t); a=a if b is None else min(a,b)
    c=F(4,L)*F(L-2,L)**(L-2); b=sup(t*t,h); c=c if b is None else min(c,b)   # l h^(l-2) t^2
    c=min(c,t*g)
    e=g*min(F(1),h**(L-1))*t                 # l z_l <= g
    return u(max(a,c,e)),u(max(h*t**(L-2),h**(L-3)*t*t,z(L)*h**(L-2)*t))
def cond(c,h,t,lp,ph,Y,l,tlo):
    v,vs,sg,pr,x11,x22,wx=map(u,c); q=radius(lp,ph,h,Y,l,tlo)
    if q is None: return None
    rl,y,n=q
    be=u(2*y*y*x11*x22); al=u(y*sg+y*y*pr)
    if be>=1: return None
    M=u(1/(1-be)); dn=1-be-al*al*M
    if dn<=0 or al*M>1: return None
    C=u(1/dn); K=u(al*C*M); d=u(2*Y*rl*y*t*ph)
    if d>=1: return None
    Yn=(1+n)*(1+K*(y*v+y*y*pr)+C*be)+K*(1+n)*y*x11+n*C*y*x11
    r={'J':M*(al+y*sg),'R<i':C*(y*v+y*y*pr)+K*y*x22*(1+2*y*x11),
       'R':(C*(y*vs+y*y*(pr/h if h else 0))+K*y*t*vs*(1+2*y*x11)+C*y*y*wx)/(1-d),'G':2*ph*rl*(1+n)*(1+C*(y*x11+be)+K*(y*v+y*y*pr))}
    return r,Yn,y,rl
def s22(h,t,lp,ph,l,tlo):
    out={}
    # i >= 2 : g>=3, mu>=1, k <= h t^4
    k=h*t**4; vo=h*t/(1-h*t**3); v=vo+k; x22=t*t*vo+k*t*t; Y=F(101,100)
    for _ in range(60):
        q=cond((v,F(0),k,F(0),k,x22,F(0)),h,t,lp,ph,Y,l,tlo)
        if q is None: return None
        if q[1]<=Y: break
        Y=u(q[1]*F(1001,1000))
    else: return None
    y=q[2]; rl=q[3]; al=y*k; be=2*y*y*k*x22; 
    M=1/(1-be); C=1/(1-be-al*al*M); K=al*C*M; d=2*Y*rl*y*t*ph; e=t*y/(1+t)
    out['i2 J']=q[0]['J']; out['i2 G']=q[0]['G']; out['i2 small n']=e/(1-d)
    out['i2 R']=(h*t*y+h*t**3*y*e+(al+be)/(1-al-be)*e+C*k*y+K*2*y*y*k*x22+C*t*t*y*y*k)/(1-d)
    # i = 1 : g>=2, mu>=1, k <= h t^3, x11 = 0 ; Psi/G0 = h z Lam/G0 has partial sums <= c h
    k=h*t**3; v=h*t/(1-h*t*t)+k; c=F(6,5); q=radius(lp,ph,h,c*h,l,tlo)
    if q is None: return None
    rl,y,_=q
    al=y*k; C=1/(1-al*al); K=al*C; d=2*c*h*ph*rl*y*t
    out['i1 Y']=y*(1+K*y*v)/c; out['i1 J']=2*al; out['i1 small n']=2*c*ph*rl*(t+y)
    out['i1 R']=(t*y*h*h+h*t**3*y*y+al/(1-al)*t*y+C*k*y)/(1-d)
    return out
def cell(nm,a,b,L,tail):
    h,t=b,1-a; tlo=1-b; l=None if tail else L; lp,ph=pis(h,t,L) if tail else pis1(h,t,L)
    if nm=='S22': return s22(h,t,lp,ph,l,tlo)
    c=classes(h,t,l)[nm]; Y=F(101,100)
    for _ in range(60):
        q=cond(c,h,t,lp,ph,Y,l,tlo)
        if q is None: return None
        if q[1]<=Y: return dict(q[0])
        Y=u(q[1]*F(1001,1000))
    return None
def job(a):
    nm,L,N,tail=a; st=[(F(k,N),F(k+1,N),0) for k in range(N)]; mx={}; bad=[]; n=0; cov=F(0)
    while st:
        x,y,dep=st.pop(); q=cell(nm,x,y,L,tail)
        if q is None or max(q.values())>=1:
            if dep<9: m=(x+y)/2; st+=[(x,m,dep+1),(m,y,dep+1)]
            else: bad.append((float(x),float(y),None if q is None else {k:round(float(v),3) for k,v in q.items() if v>=1}))
            if len(bad)>40: break
            continue
        n+=1; cov+=y-x
        for k,v in q.items():
            if v>mx.get(k,(0,))[0]: mx[k]=(v,float(y))
    return L,tail,nm,n,cov==1,bad,{k:(round(float(v[0]),4),v[1]) for k,v in mx.items()}
if __name__=='__main__':
    from multiprocessing import Pool
    lo,hi,N=map(int,sys.argv[1:4]); names=list(classes(F(1,2),F(1,2)))+['S22']; best={}; allok=True; cells=0
    jobs=[(nm,l,N,False) for l in range(lo,hi+1) for nm in names]+[(nm,hi+1,N,True) for nm in names]
    with Pool(10) as P:
        for L,tail,nm,n,ok,bad,mx in P.imap(job,jobs):
            cells+=n; allok&=ok
            if not ok or tail or L<=9: print('l>=' if tail else 'l=',L,nm,n,'ok' if ok else 'FAIL %d %s'%(len(bad),bad[:2]),mx,flush=True)
            for k,v in mx.items():
                if v[0]>best.get(k,(0,))[0]: best[k]=(v[0],v[1],L,nm)
    print('ALL OK' if allok else 'SOME FAIL','cells',cells,best)
