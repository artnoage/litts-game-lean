# fair pairs with unequal counts, a!=b, l=2..6: signs of G,R,1-+(a-b) over C0 (dominant-root certificate at h=1/2)
import itertools,multiprocessing
from fractions import Fraction as F
from c0run import ser
from tmcert import certify
def ovs(x,y): return [j for j in range(1,len(x)) if x[j:]==y[:len(x)-j]]
def num(N,M,n=400):
    h=F(1,2); f=lambda P:{i:sum(c*h**j for (ii,j),c in P.items() if ii==i) for i in {k[0] for k in P}}
    a,b=f(N),f(M); c=[]
    for k in range(n+1): c.append((a.get(k,0)-sum(b[i]*c[k-i] for i in b if 0<i<=k))/b[0])
    return next((k for k,x in enumerate(c) if x<0),None)
def job(p):
    A,B=p; o={}
    for k,(N,M) in ser(A,B).items():
        bad=num(N,M,60)
        if bad is not None: o[k]='neg@%d'%bad; continue
        try: o[k]='cert' if certify(N,M,F(1,2),F(0)) else 'open'
        except Exception as e: o[k]='err '+repr(e)[:40]
    return p,o
if __name__=='__main__':
    P=[]
    for l in range(2,7):
        W=[''.join(w) for w in itertools.product('01',repeat=l)]
        for A in W:
            for B in W:
                if A<B and A.count('0')!=B.count('0') and ovs(A,A)!=ovs(B,B) and A<=A.translate({48:49,49:48}): P.append((A,B))
    with multiprocessing.get_context('fork').Pool(12) as p: res=p.map(job,P,chunksize=4)
    from collections import Counter
    print(len(P),Counter(v for _,o in res for v in o.values()).most_common(8))
    for p,o in res:
        if set(o.values())!={'cert'}: print(p,o)
