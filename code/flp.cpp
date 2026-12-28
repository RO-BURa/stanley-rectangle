// dual simplex on a dense dictionary with a stack of saved states. maximise sum of the first n variables, z >= 0, rows v z <= r
#include <vector>
#include <cmath>
#include <cstring>
#include <algorithm>
using namespace std;typedef double D;
struct St{int m;vector<D> a,b;vector<D> za,zc,d;D obj;int bad;};
struct LP{int N,n,W;St c;vector<St> sv;long piv=0;
 void init(){c.m=0;c.a.clear();c.b.clear();c.za.assign(N*W,0);c.zc.assign(N,0);c.d.assign(W,0);c.obj=n;c.bad=0;for(int j=0;j<N;j++){c.d[j]=j<n;c.zc[j]=j<n;c.za[j*W+j]=j<n?-1:1;}
  // z_j>=0 for j<n is a row
  for(int j=0;j<n;j++){vector<D> v(N,0);v[j]=-1;add(v.data(),0);}sv.clear();}
 void add(const D*v,D r){size_t o=c.a.size();c.a.resize(o+W,0);D*q=&c.a[o];D k=r;for(int i=0;i<N;i++)if(v[i]!=0){k-=v[i]*c.zc[i];const D*y=&c.za[i*W];D f=v[i];for(int j=0;j<W;j++)q[j]-=f*y[j];}c.b.push_back(k);c.m++;}
 int solve(){for(int it=0;it<3000;it++){int m=c.m,r=-1;D w=0;
   for(int i=0;i<m;i++)if(c.b[i]<-1e-11){const D*q=&c.a[i*W];D mx=1e-14;for(int j=0;j<W;j++)mx+=q[j]*q[j];D s=c.b[i]/sqrt(mx);if(c.b[i]<-1e-10||s<-1e-10)if(r<0||s<w){r=i;w=s;}}
   if(r<0)return 1;D*q=&c.a[r*W];D mq=0;for(int j=0;j<N;j++)mq=max(mq,fabs(q[j]));int k=-1;D best=1e300;D tl=max(1e-11,1e-9*mq);
   for(int j=0;j<N;j++)if(q[j]>tl){D t=(c.d[j]+1e-12)/q[j];if(t<best)best=t;}
   if(best>=1e299)return c.b[r]<-1e-9?0:1;
   for(int j=0;j<N;j++)if(q[j]>tl&&c.d[j]/q[j]<=best&&(k<0||q[j]>q[k]))k=j;
   if(k<0)return 2;
   D p=1/q[k],B=-c.b[r]*p;D row[64]={0};for(int j=0;j<W;j++)row[j]=-q[j]*p;row[k]=p;piv++;
   for(int i=0;i<m;i++)if(i!=r){D*x=&c.a[i*W];D f=x[k];if(f!=0){x[k]=0;c.b[i]+=f*B;for(int j=0;j<W;j++)x[j]+=f*row[j];}}
   for(int i=0;i<N;i++){D*x=&c.za[i*W];D f=x[k];if(f!=0){x[k]=0;c.zc[i]+=f*B;for(int j=0;j<W;j++)x[j]+=f*row[j];}}
   D f=c.d[k];c.d[k]=0;c.obj-=f*B;for(int j=0;j<W;j++)c.d[j]+=f*row[j];
   for(int j=0;j<N;j++)if(c.d[j]<0){if(c.d[j]<-1e-9)c.bad=1;c.d[j]=0;}
   memcpy(q,row,W*sizeof(D));c.b[r]=B;if(!(fabs(c.obj)<1e6))return 2;}
  return 2;}
};
extern "C"{
void*lp_new(int N,int n){LP*l=new LP;l->N=N;l->n=n;l->W=(N+7)/8*8;l->init();return l;}
void lp_free(void*p){delete(LP*)p;}
void lp_reset(void*p){((LP*)p)->init();}
void lp_push(void*p,const D*v,const D*r,int k){LP*l=(LP*)p;l->sv.push_back(l->c);for(int i=0;i<k;i++)l->add(v+i*l->N,r[i]);}
void lp_pop(void*p,int lev){LP*l=(LP*)p;if((int)l->sv.size()>lev){swap(l->c,l->sv[lev]);l->sv.resize(lev);}}
int lp_level(void*p){return ((LP*)p)->sv.size();}
int lp_solve(void*p,D*z,D*o){LP*l=(LP*)p;int s=l->solve();if(l->c.bad)s=s==1?1:s;*o=l->c.obj;for(int i=0;i<l->N;i++)z[i]=l->c.zc[i];return s;}
int lp_val(void*p,const D*v,const D*r,int k,D*o){LP*l=(LP*)p;St keep=l->c;for(int i=0;i<k;i++)l->add(v+i*l->N,r[i]);int s=l->solve();*o=l->c.obj;swap(l->c,keep);return s;}
}
