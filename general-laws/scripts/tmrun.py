from tmcert import *
import multiprocessing; Pool=multiprocessing.get_context("fork").Pool
import sys
R={('0011','0101'):(F(7,20),F(13,20)),('0011','1010'):(F(7,20),F(13,20)),('0101','0110'):(F(31,100),F(66,100)),('0101','1001'):(F(34,100),F(69,100)),('0110','1001'):(F(7,20),F(13,20)),
('01001','01010'):(F(44,100),F(70,100)),('01010','10001'):(F(52,100),F(65,100)),('01010','10010'):(F(44,100),F(70,100))}
jobs=[]
for (A,B),(lo,hi) in R.items():
    for k in ('F','FA','RT','JD','JA'):
        n=64
        for i in range(n): jobs.append((A,B,k,lo+(hi-lo)*i/n,lo+(hi-lo)*(i+1)/n,6))
res={}
with Pool(13) as p:
    for key,(bad,n) in p.imap_unordered(job,jobs,chunksize=2):
        r=res.setdefault(key,[0,[]]); r[0]+=n; r[1]+=bad
for k in sorted(res): print(*k,'certified boxes',res[k][0],'open',len(res[k][1]),(float(min(x[0] for x in res[k][1])),float(max(x[1] for x in res[k][1]))) if res[k][1] else '',flush=True)
print('FINISHED')
