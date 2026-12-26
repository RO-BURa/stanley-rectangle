// maximize sum sides of 4 tilted squares in 1 x X via penalty random-restart local search
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t S=88172645463325252ULL; static inline double U(){S^=S<<13;S^=S>>7;S^=S<<17;return (S>>11)*0x1p-53;}
double X;int N;
typedef struct{double x,y,s,t;}Q;
static double sep(Q*a,Q*b){ // max over edge normals of gap (neg = overlap)
 double best=-1e9;for(int k=0;k<4;k++){double t=(k<2?a->t:b->t)+(k&1?M_PI/2:0);double c=cos(t),n=sin(t);
  double d=fabs((b->x-a->x)*c+(b->y-a->y)*n);double o=(k<2?b->t:a->t);double e=t-o;
  double h=((k<2?a->s:b->s)+(k<2?b->s:a->s)*(fabs(cos(e))+fabs(sin(e))))/2;if(d-h>best)best=d-h;}return best;}
static double pen(Q*q,int i){double p=0;double h=q[i].s*(fabs(cos(q[i].t))+fabs(sin(q[i].t)))/2,v;
 if((v=h-q[i].x)>0)p+=v;if((v=q[i].x+h-X)>0)p+=v;if((v=h-q[i].y)>0)p+=v;if((v=q[i].y+h-1)>0)p+=v;
 for(int j=0;j<N;j++)if(j!=i){v=-sep(&q[i],&q[j]);if(v>0)p+=v;}return p;}
int main(int c,char**v){X=atof(v[1]);N=atoi(v[2]);int R=atoi(v[3]);double tmin=atof(v[4]);S^=(uint64_t)atoi(v[5])*0x9E3779B97F4A7C15ULL;double best=0;Q bq[16];
 for(int r=0;r<R;r++){Q q[16];for(int i=0;i<N;i++){q[i]=(Q){U()*X,U(),.02+.2*U(),U()*M_PI/2};} // tmin: at least square 0 tilted >= tmin
  q[0].t=tmin+U()*(M_PI/2-2*tmin);
  int IT=150000;double lam=6;for(int k=0;k<IT;k++){double f=1-(double)k/IT;double T=.03*f*f*f+1e-7,st=.25*f*f*f+2e-5;lam=3+20*(1-f);int i=U()*N;Q o=q[i];double p0=pen(q,i);
   int m=U()*4;double g=(U()+U()-1)*st;
   if(m==0)q[i].x+=g;else if(m==1)q[i].y+=g;else if(m==2)q[i].t+=3*g;else {q[i].s+=g;if(U()<.5){q[i].x+=(U()<.5?g:-g)/2;q[i].y+=(U()<.5?g:-g)/2;}}
   int ok=q[i].s>0&&!(i==0&&(({double w=fmod(fmod(q[0].t,M_PI/2)+M_PI/2,M_PI/2);w<tmin||w>M_PI/2-tmin;})));
   double d=ok?(q[i].s-o.s)-lam*(pen(q,i)-p0):-1e9;if(d<0&&U()>=exp(d/T))q[i]=o;}
  double tot=0,P=0;for(int i=0;i<N;i++){tot+=q[i].s;P+=pen(q,i);}tot-=2*P; if(tot>best){best=tot;for(int i=0;i<N;i++)bq[i]=q[i];}}
 printf("%.3f best %.5f |",X,best);for(int i=0;i<N;i++)printf(" s%.3f@%.1f",bq[i].s,fmod(fmod(bq[i].t*180/M_PI,90)+90,90));puts("");}
