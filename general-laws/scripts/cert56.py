"""Certificate (exact rationals): coin with p_0=h in (0,1), no slide, neither word constant, equal letter counts, a!=b, l=4,5,6.
On each h-interval every quantity is bounded above by its monomials at the worst endpoints; all test expressions are increasing in a,b,u,v,pi.
Verified: 1-r+2 pi r^l<=0 and u+v+2ab<=1, a+b+2ab+2uv/(u+v)<=1, a+b+ab+uv+max(a,b)<=1. Output: the h-intervals that are not certified."""
import itertools
from fractions import Fraction as F
def ovl(x,y):
    l=len(x); return [j for j in range(1,l) if x[j:]==y[:l-j]]
def slide(A,B):
    l=len(A); return any(len(set(y[l-j:]))==1 for x,y in ((A,B),(B,A)) for j in ovl(x,y))
RS=[1+F(k,100) for k in range(1,60)]
def okay(T,l,lo,hi):
    z,o=hi,1-lo   # upper bounds for p0,p1
    ev=lambda L,r:sum((z**i*o**j*r**(i+j) for i,j in L),F(0))
    pi=z**T[4][0]*o**T[4][1]
    for r in RS:
        if 1-r+2*pi*r**l>0: continue
        a,b,u,v=(ev(L,r) for L in T[:4]); m=2*u*v/(u+v) if u+v else 0
        if u+v+2*a*b<=1 and a+b+2*a*b+m<=1 and a+b+a*b+u*v+max(a,b)<=1: return True
        if u+v>1 or a+b>1: return False
    return False
def cover(T,l,lo,hi,d,out):
    if okay(T,l,lo,hi): return 1
    if d==0: out.append((lo,hi)); return 0
    m=(lo+hi)/2; return cover(T,l,lo,m,d-1,out)+cover(T,l,m,hi,d-1,out)
for l in ((4,5,6) if __name__=="__main__" else ()):
    seen={}; n=0
    for A,B in itertools.combinations(list(itertools.product((0,1),repeat=l)),2):
        if sum(A)!=sum(B) or len(set(A))<2 or slide(A,B): continue
        w=lambda x,y: tuple((y[l-j:].count(0),y[l-j:].count(1)) for j in ovl(x,y))
        a,b,u,v=w(A,A),w(B,B),w(A,B),w(B,A)
        if a==b: continue
        n+=1; seen.setdefault((a,b,u,v,(A.count(0),A.count(1))),[]).append((''.join(map(str,A)),''.join(map(str,B))))
    left=0; boxes=0
    for T,ws in seen.items():
        out=[]; boxes+=cover(T,l,F(0),F(1),11,out)
        if out: left+=1; print('  l',l,ws,'not certified: %.4f to %.4f'%(out[0][0],out[-1][1]))
    print('l',l,'pairs',n,'classes',len(seen),'certified intervals',boxes,'classes with a remaining range',left,flush=True)
