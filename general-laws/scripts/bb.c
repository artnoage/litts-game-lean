/* Rigorous one-point test for all pairs of nonconstant words, length l, at least three letters together.
   fixed point 2^-44, every product rounded up (hi) or down (lo). Pattern = restricted growth string of AB.
   For a law box: weight of a block <= min(product of upper ends, prod (m_i/m)^m_i). pi <= min over A,B.
   Boxes with sum of lower ends > 1 or p(A),p(B) incompatible are dropped. Test at some r=1+k/400, k=1..320:
   1-r+2 pi r^l<=0, u+v+2ab<=1, a+b+2ab+2uv/(u+v)<=1, a+b+ab+uv+max(a,b)<=1. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long U; typedef unsigned __int128 W;
#define SH 44
#define ONE (1ull<<SH)
static int l;
#ifndef BIN
#define BIN 0
#endif
 static U rp[321][7]; static int x[12];
static inline U up(U a,U b){return (U)(((W)a*b+ONE-1)>>SH);} static inline U dn(U a,U b){return (U)(((W)a*b)>>SH);}
static U mono(const int*w,int m){int c[12]={0};for(int i=0;i<m;i++)c[w[i]]++;W num=1,den=1;for(int i=0;i<m;i++)den*=m;for(int i=0;i<12;i++)for(int j=0;j<c[i];j++)num*=c[i];return (U)((num*ONE+den-1)/den);}
typedef struct{int n;int j[6];const int*w[6];U cap[6];}Ov;
static void ov(const int*A,const int*B,Ov*o){o->n=0;for(int j=1;j<l;j++){int ok=1;for(int i=j;i<l&&ok;i++)ok=A[i]==B[i-j];if(ok){o->j[o->n]=j;o->w[o->n]=B+l-j;o->cap[o->n]=mono(B+l-j,j);o->n++;}}}
static U val(const Ov*o,const U*hi,int k){U s=0;for(int t=0;t<o->n;t++){U p=ONE;if(hi){for(int i=0;i<o->j[t];i++)p=up(p,hi[o->w[t][i]]);if(p>o->cap[t])p=o->cap[t];}else p=o->cap[t];s+=up(p,rp[k][o->j[t]]);}return s;}
static Ov a,b,u,v;static U capA,capB;static U last;
static int test(const U*hi){U pi=capA<capB?capA:capB;if(hi){U p=ONE,q=ONE;for(int i=0;i<l;i++){p=up(p,hi[x[i]]);q=up(q,hi[x[l+i]]);}if(p<pi)pi=p;if(q<pi)pi=q;}
 U best=~0ull;int seen=0;
 for(int k=1;k<=320;k++){U r1=(ONE/400)*k;/* r-1 rounded down */ if(2*up(pi,rp[k][l])>r1)continue;
  U A=val(&a,hi,k),B=val(&b,hi,k),P=val(&u,hi,k),V=val(&v,hi,k);U ab=up(A,B),pv=up(P,V);U m=P+V?(U)(((W)2*P*V+(P+V)-1)/(P+V)):0;
  U t1=P+V+2*ab,t2=A+B+2*ab+m,t3=A+B+ab+pv+(A>B?A:B);U t=t1>t2?t1:t2;if(t3>t)t=t3;if(t<best)best=t;if(best<=ONE){last=best;return 1;}if(seen++>3)break;}
 last=best;return 0;}
static long boxes;static int nl;static int da[12],db[12]; /* counts after cancelling common letters */
static int bb(U*lo,U*hi,int d){U s=0;for(int i=0;i<nl;i++)s+=lo[i];if(s>ONE)return 1;
 U H[12];for(int i=0;i<nl;i++){U m=ONE-(s-lo[i]);H[i]=hi[i]<m?hi[i]:m;}
 U pa=ONE,pb=ONE,qa=ONE,qb=ONE;for(int i=0;i<nl;i++){for(int j=0;j<da[i];j++){pa=dn(pa,lo[i]);qa=up(qa,H[i]);}for(int j=0;j<db[i];j++){pb=dn(pb,lo[i]);qb=up(qb,H[i]);}}
 if(pa>qb||pb>qa)return 1;boxes++;if(test(H))return 1;if(d==0)return 0;
 int k=0;for(int i=1;i<nl;i++)if(H[i]-lo[i]>H[k]-lo[k])k=i;U m=(lo[k]+H[k])/2;U L2[12],H2[12];memcpy(L2,lo,sizeof L2);memcpy(H2,H,sizeof H2);H2[k]=m;if(!bb(L2,H2,d-1))return 0;memcpy(H2,H,sizeof H2);L2[k]=m;return bb(L2,H2,d-1);}
static long npat,ncrude,nbb,nfail,nskipO,nskipS,nskipE;static U worst;static int wx[12];
static int slide(const Ov*o){for(int t=0;t<o->n;t++){int s=1;for(int i=1;i<o->j[t];i++)s&=o->w[t][i]==o->w[t][0];if(s)return 1;}return 0;}
static long nimp;/* pure slide: new letters T^i and the other word starts with T^i */
static int pure(const Ov*o,const int*first){for(int t=0;t<o->n;t++){int s=1;for(int i=0;i<o->j[t];i++)s&=o->w[t][i]==o->w[t][0]&&first[i]==o->w[t][0];if(s)return 1;}return 0;}
static int eqv(const Ov*p,const Ov*q){if(p->n!=q->n)return 0;for(int t=0;t<p->n;t++){if(p->j[t]!=q->j[t])return 0;int c[12]={0};for(int i=0;i<p->j[t];i++){c[p->w[t][i]]++;c[q->w[t][i]]--;}for(int i=0;i<12;i++)if(c[i])return 0;}return 1;}
static void doit(int k){nl=k;if(BIN?k!=2:k<3)return;int*A=x,*B=x+l;if(!memcmp(A,B,l*sizeof(int)))return;int ca[12]={0},cb[12]={0};for(int i=0;i<l;i++){ca[A[i]]++;cb[B[i]]++;}
 int ma=0,mb=0;for(int i=1;i<k;i++){if(ca[i]>ca[ma])ma=i;if(cb[i]>cb[mb])mb=i;}if(ca[ma]==l||cb[mb]==l)return; if(l>2&&ca[ma]==l-1&&cb[mb]==l-1&&ma==mb){nskipO++;return;}
 /* p(A)=p(B) impossible if the count difference has one sign only */ int po=0,ne=0;for(int i=0;i<k;i++){po|=ca[i]>cb[i];ne|=ca[i]<cb[i];}
 ov(A,A,&a);ov(B,B,&b);ov(A,B,&u);ov(B,A,&v);if(eqv(&a,&b)){nskipE++;return;}
 if(l>=4&&(pure(&u,A)||pure(&v,B))){nskipS++;return;}
 if(slide(&u)||slide(&v))nimp++;
 npat++;capA=mono(A,l);capB=mono(B,l);if(test(0)){ncrude++;if(last>worst){worst=last;memcpy(wx,x,sizeof x);}return;}
 for(int i=0;i<12;i++){int m=ca[i]<cb[i]?ca[i]:cb[i];da[i]=ca[i]-m;db[i]=cb[i]-m;}U lo[12]={0},hi[12];for(int i=0;i<12;i++)hi[i]=ONE;nbb++;long b0=boxes;if(!bb(lo,hi,60)){nfail++;printf("FAIL ");}else if(nbb>40)return;
 for(int i=0;i<2*l;i++){if(i==l)putchar('/');putchar('a'+x[i]);}printf(" boxes %ld\n",boxes-b0);fflush(stdout);}
static void rec(int i,int k){if(i==2*l){doit(k);return;}for(int c=0;c<=k;c++){x[i]=c;rec(i+1,c==k?k+1:k);}}
int main(int c,char**g){l=atoi(g[1]);for(int k=1;k<=320;k++){rp[k][0]=ONE;U r=(U)(((W)ONE*(400+k)+399)/400);for(int j=1;j<=6;j++)rp[k][j]=up(rp[k][j-1],r);}
 rec(0,0);printf("l=%d patterns %ld (skipped: same letter l-1 times in both %ld, a=b %ld, pure slides %ld) impure slides included %ld crude %ld branch-and-bound %ld boxes %ld FAILED %ld; worst crude value %.4f ",l,npat,nskipO,nskipE,nskipS,nimp,ncrude,nbb,boxes,nfail,(double)worst/ONE);for(int i=0;i<2*l;i++){if(i==l)putchar('/');putchar('a'+wx[i]);}puts("");}
