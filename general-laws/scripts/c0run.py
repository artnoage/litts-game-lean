# item 1: coin pairs left over by the one-point test: G,R,1-a+b,1+a-b over C0 positive (dominant root certificate, tmcert.py), on the ranges of tmrun.py
from tmcert import *
from ivcert import ov,pm,pa,binpow
import multiprocessing
def ser(A,B):
    l=len(A); a,b,u,v=ov(A,A),ov(B,B),ov(A,B),ov(B,A); o={(0,0):1}; S=pm({(l,0):1},binpow(A.count('0'),A.count('1'))); L={(0,0):1,(1,0):-1}
    R=pa((1,o),(1,a),(1,b),(-1,u),(-1,v)); G=pa((1,o),(1,a),(1,b),(2,pm(a,b)),(-2,pm(u,v))); C=pa((1,pm(L,G)),(2,pm(S,R)))
    return {'G':(G,C),'R':(R,C),'J':(pa((1,o),(-1,a),(1,b)),C),'JA':(pa((1,o),(1,a),(-1,b)),C)}
def job2(x):
    A,B,k,lo,hi,d=x; N,M=ser(A,B)[k]; return (A,B,k),cover(N,M,lo,hi,d)
R={('0011','1010'):(F(7,20),F(13,20)),('0101','0110'):(F(31,100),F(66,100)),('0101','1001'):(F(34,100),F(69,100)),('0110','1001'):(F(7,20),F(13,20)),
('01001','01010'):(F(44,100),F(70,100)),('01010','10001'):(F(52,100),F(65,100)),('01010','10010'):(F(44,100),F(70,100))}
if __name__=='__main__':
    jobs=[(A,B,k,lo+(hi-lo)*i/64,lo+(hi-lo)*(i+1)/64,7) for (A,B),(lo,hi) in R.items() for k in ('G','R','J','JA') for i in range(64)]; res={}
    with multiprocessing.get_context('fork').Pool(13) as p:
        for key,(bad,n) in p.imap_unordered(job2,jobs,chunksize=2): r=res.setdefault(key,[0,[]]); r[0]+=n; r[1]+=bad
    for k in sorted(res): print(*k,'boxes',res[k][0],'open',len(res[k][1]),(float(min(x[0] for x in res[k][1])),float(max(x[1] for x in res[k][1]))) if res[k][1] else '',flush=True)
    print('FINISHED')
