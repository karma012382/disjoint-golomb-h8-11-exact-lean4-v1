// Third, separately written exhaustive check of H(I,J) > N.  Nothing is taken from the package.
//   dgr3 THREADS nomirror|mirror I J N [I J N ...]
// 1. optimal lengths G(r): established here, r = 2,3,..., each from the smaller ones
// 2. all J-mark rulers in {1..N}
// 3. own integer point weights (gradient descent on  I*log sum_R exp(-w(R)) + sum of the I*J largest weights)
// 4. depth first search in increasing weight, with the budget recomputed at every node from the free points
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <vector>
#include <array>
#include <thread>
#include <atomic>
#include <mutex>
#include <algorithm>
#include <numeric>
#include <chrono>
#include <random>
#include <functional>
using namespace std;
typedef uint64_t u64; typedef int64_t i64;
struct B { u64 a[3]; };
static inline B zero(){ return B{{0,0,0}}; }
static inline void put(B&x,int i){ x.a[i>>6]|=1ull<<(i&63); }
static inline bool has(const B&x,int i){ return x.a[i>>6]>>(i&63)&1; }
static inline bool meet(const B&x,const B&y){ return (x.a[0]&y.a[0])|(x.a[1]&y.a[1])|(x.a[2]&y.a[2]); }
static inline B orr(B x,const B&y){ x.a[0]|=y.a[0];x.a[1]|=y.a[1];x.a[2]|=y.a[2];return x; }
static inline B shl(const B&x,int s){ B r; if(s>=128){ s-=128; r.a[2]=s?x.a[0]<<s:x.a[0]; r.a[1]=r.a[0]=0; if(s>=64) r.a[2]=0; return r; }
  if(s>=64){ s-=64; r.a[0]=0; r.a[1]=x.a[0]<<s; r.a[2]=s?(x.a[1]<<s|x.a[0]>>(64-s)):x.a[1]; return r; }
  if(!s) return x; r.a[0]=x.a[0]<<s; r.a[1]=x.a[1]<<s|x.a[0]>>(64-s); r.a[2]=x.a[2]<<s|x.a[1]>>(64-s); return r; }
static inline int cnt(const B&x){ return __builtin_popcountll(x.a[0])+__builtin_popcountll(x.a[1])+__builtin_popcountll(x.a[2]); }
static int TH=1;
static double now(){ return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
static void par(const function<void(int)>&f){ if(TH==1){ f(0); return; } vector<thread> t; for(int i=0;i<TH;i++) t.emplace_back(f,i); for(auto&x:t) x.join(); }

// ---------- rulers ------------------------------------------------------------------
static int G[32];                       // G[r] = least length of an r-mark ruler, r <= known
struct Enum {
  int J,L,h; bool stopFirst; atomic<bool>*stop; vector<array<uint8_t,16>> *out; int p[16];
  // rev: bit k-1 set iff a mark lies k below the last mark; used: bit d-1 set iff d is a difference
  // Of a shape and its mirror image keep the one whose h-th mark is nearer to its start than the
  // h-th mark from the end is to the end (h=(J-1)/2): then p[h] < length/2, so 2 p[h] <= L-1.
  // bad: bit g-1 set iff a mark g above the last one would repeat a difference.  After a step g0 the new set is
  // (bad shifted down by g0) together with all used differences: if last'+g-m = last'-m' then g = m-m' is used.
  static inline B shr(const B&x,int s){ B r; int q=s>>6,t=s&63; for(int k=0;k<3;k++){ r.a[k]=k+q<3?x.a[k+q]>>t:0; if(t&&k+q+1<3) r.a[k]|=x.a[k+q+1]<<(64-t); } return r; }
  void go(int i,const B&rev,const B&used,const B&bad){
    if(i==J){ int len=p[J-1]; if(p[h]>=len-p[J-1-h]) return; array<uint8_t,16> r{}; for(int k=0;k<J;k++) r[k]=p[k]; out->push_back(r); if(stopFirst) *stop=true; return; }
    if(stop->load(memory_order_relaxed)) return;
    int last=p[i-1], hi=L-G[J-i];
    if(i<=h) hi=min(hi,(L-1)/2-G[h-i+1]);
    { // the J-i gaps still to come are different unused numbers
      int need=J-i,sum=0; for(int k=0;k<3&&need;k++){ u64 t=~used.a[k]; while(t&&need){ sum+=64*k+__builtin_ctzll(t)+1; t&=t-1; need--; } } if(last+sum>L) return; }
    int top=hi-last; if(top<1) return;
    for(int k=0;k<3&&64*k<top;k++){ u64 t=~bad.a[k]; if(top-64*k<64) t&=(1ull<<(top-64*k))-1;
      while(t){ int g=64*k+__builtin_ctzll(t)+1; t&=t-1;
        B nw=shl(rev,g); put(nw,g-1); p[i]=last+g; B us=orr(used,nw); go(i+1,nw,us,orr(shr(bad,g),us)); } }
  }
};
// all shapes with J marks, first mark 0, length <= L, one of each mirror pair
static vector<array<uint8_t,16>> shapes(int J,int L,bool first){
  vector<array<uint8_t,16>> all; mutex mu; atomic<bool> stop(false); vector<pair<int,int>> job;
  for(int a=1;a<=L;a++) for(int b=a+1;b<=L;b++) job.push_back({a,b});
  atomic<size_t> nx(0);
  par([&](int){ vector<array<uint8_t,16>> mine; Enum e; e.J=J;e.L=L;e.h=(J-1)/2;e.stopFirst=first;e.stop=&stop;e.out=&mine;
    for(size_t q;(q=nx++)<job.size();){ if(stop) break; int a=job[q].first,b=job[q].second;
      if(b==2*a) continue; if(a>L-G[J-1]||b>L-G[J-2]) continue;
      if(1<=e.h&&a>(L-1)/2-G[e.h]) continue; if(2<=e.h&&b>(L-1)/2-G[e.h-1]) continue;
      e.p[0]=0;e.p[1]=a;e.p[2]=b; B rev=zero(),us=zero(); put(rev,b-a-1);put(rev,b-1); us=rev; put(us,a-1);
      if(J==3){ array<uint8_t,16> r{}; r[1]=a;r[2]=b; if(a<b-a){ mine.push_back(r); if(first) stop=true; } continue; }
      { B u1=zero(); put(u1,a-1); e.go(3,rev,us,orr(Enum::shr(u1,b-a),us)); } }
    lock_guard<mutex> g(mu); all.insert(all.end(),mine.begin(),mine.end()); });
  return all;
}
static void lengths(int upto){          // G[r] from the smaller values only: nothing at G-1, something at G
  G[0]=0;G[1]=0;G[2]=1;
  for(int r=3;r<=upto;r++){ double t=now(); int L=G[r-1]+1;
    // jump: a found ruler of length L0 gives an upper bound, then the exhaustive run at L0-1 decides
    int step=1; vector<array<uint8_t,16>> s; int lo=L-1, hi=L; while((s=shapes(r,hi,true)).empty()){ lo=hi; step=min(step*2,16); hi+=step; }
    int best=1000; for(auto&x:s) best=min(best,(int)x[r-1]);
    for(;;){ auto z= best-1>lo? shapes(r,best-1,true): vector<array<uint8_t,16>>(); if(z.empty()) break; for(auto&x:z) best=min(best,(int)x[r-1]); }
    G[r]=best; printf("G(%d)=%d  %.1fs\n",r,best,now()-t); fflush(stdout); }
}
// ---------- one cell ------------------------------------------------------------------
struct Cell { int I,J,N; };
static vector<array<uint8_t,16>> SH; static int SHJ=0,SHL=0;

struct Cand { B m; int w; };
struct Lazy; struct Ctx { Lazy*lz; vector<vector<Cand>> lst; vector<size_t> len; vector<i64> nodes; vector<B> pick; };
static int I_,J_,N_,U_; static vector<int> W; static vector<int> order_; static atomic<bool> found_; static mutex mu_; static vector<B> fam_;
static i64 Wtot; static B ALL;
// Largest total weight that the k*J points still to be covered can have.
// Free points: ALL minus used.  Points of `cover` complement cannot be used by any candidate.
static inline i64 budget(const B&used,const B&cover,i64 freeW,int nun){
  // nun = number of free points that stay unused (constant N-I*J).  Unusable points first, then the lightest.
  B dead; int nd=0; i64 s=freeW;
  for(int q=0;q<3;q++){ dead.a[q]=ALL.a[q]&~used.a[q]&~cover.a[q]; u64 t=dead.a[q]; nd+=__builtin_popcountll(t); while(t){ int b=__builtin_ctzll(t); t&=t-1; s-=W[64*q+b]; } }
  if(nd>nun) return -1;
  for(size_t i=0;nd<nun;i++){ int x=order_[i]; if(has(used,x)||has(dead,x)) continue; s-=W[x]; nd++; }
  return s;
}
// Level z holds the entries of the level above it, from entry `from` on, that miss the ruler `avoid`; it is
// filled only as far as the search asks for it.  Level 0 is the complete sorted list.
struct Lev { vector<Cand> v; size_t n=0,from=0; B avoid; bool end=false; };
struct Lazy { Lev z[17]; const Cand*top; size_t topn; };
// Looks no further than weight wmax: entries beyond it are of no use to the caller.
static bool more(Lazy&l,int t,i64 wmax){
  Lev&a=l.z[t]; size_t before=a.n; const size_t CH=384;
  while(!a.end&&a.n==before){
    const Cand*src; size_t have;
    if(t==1){ src=l.top; have=l.topn; if(a.from>=have){ a.end=true; break; } }
    else { if(a.from>=l.z[t-1].n&&!more(l,t-1,wmax)){ break; } src=l.z[t-1].v.data(); have=l.z[t-1].n; }
    if(src[a.from].w>wmax) break; size_t to=min(a.from+CH,have); if(a.v.size()<a.n+CH) a.v.resize(2*a.v.size()+2*CH);
    size_t o=a.n; Cand*dst=a.v.data(); const B x=a.avoid;
    for(size_t q=a.from;q<to;q++){ dst[o]=src[q]; o+=!meet(src[q].m,x); }
    a.n=o; a.from=to;
  }
  return a.n>before;
}
static void rec(Ctx&c,int k,int depth,const B&used,i64 freeW){
  c.nodes[k]++; if(found_.load(memory_order_relaxed)) return;
  Lev&L=c.lz->z[depth]; i64 d=budget(used,ALL,freeW,U_);
  for(size_t i=0;;i++){
    if(i>=L.n&&!more(*c.lz,depth,d/k)) return;
    const Cand x=L.v[i]; if((i64)x.w*k>d) return;
    c.pick[depth]=x.m;
    if(k==1){ lock_guard<mutex> g(mu_); if(!found_){ found_=true; fam_=c.pick; } return; }
    Lev&M=c.lz->z[depth+1]; M.n=0; M.from=i+1; M.avoid=x.m; M.end=false;
    rec(c,k-1,depth+1,orr(used,x.m),freeW-x.w);
    if(found_.load(memory_order_relaxed)) return;
  }
}
static B mirrorB(const B&x){ B r=zero(); for(int i=0;i<N_;i++) if(has(x,i)) put(r,N_-1-i); return r; }
static bool lessB(const B&x,const B&y){ for(int i=2;i>=0;i--) if(x.a[i]!=y.a[i]) return x.a[i]<y.a[i]; return false; }

static void weights(const vector<B>&R,int iters){
  // minimise F(w)= I*log sum exp(-w(R)) + sum of the I*J largest w ; symmetric w
  size_t n=R.size(); int H=(N_+1)/2; vector<double> w(H,0.0),m(H,0),v(H,0),bestw=w; double best=1e300;
  vector<uint8_t> mk(n*J_); for(size_t i=0;i<n;i++){ int o=0; for(int x=0;x<N_;x++) if(has(R[i],x)) mk[i*J_+o++]=min(x,N_-1-x); }
  mt19937_64 rng(1); int TH0=TH; TH=1; size_t cap=n>5000000?500000:120000; vector<size_t> pickd; if(n>cap){ pickd.resize(cap); for(auto&z:pickd) z=rng()%n; }
  size_t mcount=n>cap?cap:n; vector<vector<double>> hist(TH,vector<double>(H)); vector<double> zs(TH),mn(TH); vector<float> val(mcount);
  for(int it=0;it<iters;it++){
    float wf[96]; for(int i=0;i<H;i++) wf[i]=w[i];
    par([&](int t){ size_t a=mcount*t/TH,b=mcount*(t+1)/TH; float q=1e30; for(size_t i=a;i<b;i++){ const uint8_t*p=&mk[(n>cap?pickd[i]:i)*J_]; float s=0; for(int j=0;j<J_;j++) s+=wf[p[j]]; val[i]=s; if(s<q) q=s; } mn[t]=q; });
    double lo=*min_element(mn.begin(),mn.end());
    par([&](int t){ size_t a=mcount*t/TH,b=mcount*(t+1)/TH; auto&hh=hist[t]; fill(hh.begin(),hh.end(),0.0); double z=0; for(size_t i=a;i<b;i++){ float e=lo-val[i]; if(e<-30) continue; double x=exp((double)e); z+=x; const uint8_t*p=&mk[(n>cap?pickd[i]:i)*J_]; for(int j=0;j<J_;j++) hh[p[j]]+=x; } zs[t]=z; });
    double Z=0; for(double z:zs) Z+=z; vector<double> g(H,0); for(int i=0;i<H;i++){ for(int t=0;t<TH;t++) g[i]-=I_*hist[t][i]/Z; }
    vector<int> o(N_); iota(o.begin(),o.end(),0); stable_sort(o.begin(),o.end(),[&](int a,int b){ return w[min(a,N_-1-a)]>w[min(b,N_-1-b)]; });
    double top=0; 
    // smoothed choice of the unused points: spread the N-IJ unused mass over the lightest points
    vector<double> pt(N_); double T=0.05,lo2=-50,hi2=1e3; for(int i=0;i<N_;i++) pt[i]=w[min(i,N_-1-i)];
    for(int s=0;s<60;s++){ double mid=(lo2+hi2)/2,sum=0; for(double x:pt) sum+=1/(1+exp((x-mid)/T)); if(sum>U_) hi2=mid; else lo2=mid; }
    for(int i=0;i<N_;i++){ double un=U_?1/(1+exp((pt[i]-lo2)/T)):0; g[min(i,N_-1-i)]+=1-un; }
    for(int i=0;i<I_*J_;i++) top+=w[min(o[i],N_-1-o[i])];
    double F=I_*(log(Z)-lo)+top; if(F<best){ best=F; bestw=w; }
    double lr=0.15*(1-(double)it/iters)+0.002; for(int i=0;i<H;i++){ m[i]=0.9*m[i]+0.1*g[i]; v[i]=0.99*v[i]+0.01*g[i]*g[i]; double mh=m[i]/(1-pow(0.9,it+1)),vh=v[i]/(1-pow(0.99,it+1)); w[i]-=lr*mh/(sqrt(vh)+1e-9); }
  }
  TH=TH0; double mnw=*min_element(bestw.begin(),bestw.end()); // a constant added to every point changes nothing
  W.assign(192,0); for(int i=0;i<N_;i++) W[i]=(int)llround((bestw[min(i,N_-1-i)]-mnw)*20000);
  printf("  weights: F=%.3f  exp(F/I)=%.0f\n",best,exp(best/I_));
}
static bool solve(Cell z,bool mir){
  double t0=now(); I_=z.I;J_=z.J;N_=z.N;U_=N_-I_*J_; if(U_<0){ printf("I=%d J=%d N=%d NONE (too few points)\n",I_,J_,N_); return false; }
  if(SHJ!=J_||SHL<N_-1){ SH=shapes(J_,N_-1,false); SHJ=J_;SHL=N_-1; }
  vector<B> R; for(auto&s:SH){ int len=s[J_-1]; for(int o=0;o+len<N_;o++){ B x=zero(),y=zero(); for(int j=0;j<J_;j++){ put(x,o+s[j]); put(y,o+len-s[j]); } R.push_back(x);R.push_back(y);} }
  printf("I=%d J=%d N=%d rulers=%zu (%.0fs)\n",I_,J_,N_,R.size(),now()-t0); fflush(stdout);
  if((int)R.size()<I_){ printf("RESULT I=%d J=%d N=%d rulers=%zu NONE %.0fs\n",I_,J_,N_,R.size(),now()-t0); fflush(stdout); return false; }
  weights(R,300);
  ALL=zero(); for(int i=0;i<N_;i++) put(ALL,i);
  order_.resize(N_); iota(order_.begin(),order_.end(),0); stable_sort(order_.begin(),order_.end(),[&](int a,int b){return W[a]<W[b];});
  Wtot=0; for(int i=0;i<N_;i++) Wtot+=W[i];
  i64 d0=budget(zero(),ALL,Wtot,U_);
  auto wt=[&](const B&x){ i64 s=0; for(int q=0;q<3;q++){ u64 t=x.a[q]; while(t){ s+=W[64*q+__builtin_ctzll(t)]; t&=t-1; } } return s; };
  // order: weight, then mirror pair, then side
  struct E{ i64 w; B key; B m; int side; }; vector<E> e; e.reserve(R.size()); i64 least=INT64_MAX; vector<i64> ww(R.size());
  for(size_t i=0;i<R.size();i++){ ww[i]=wt(R[i]); least=min(least,ww[i]); }
  i64 cap0=d0-least*(I_-1);
  for(size_t i=0;i<R.size();i++) if(ww[i]<=cap0){ B q=mirrorB(R[i]); bool s=lessB(q,R[i]); e.push_back({ww[i],s?q:R[i],R[i],(int)s}); }
  size_t nr=R.size(); vector<B>().swap(R);
  sort(e.begin(),e.end(),[](const E&a,const E&b){ if(a.w!=b.w) return a.w<b.w; if(lessB(a.key,b.key)) return true; if(lessB(b.key,a.key)) return false; return a.side<b.side; });
  vector<Cand> L(e.size()); vector<char> side(e.size()); for(size_t i=0;i<e.size();i++){ L[i].m=e[i].m; L[i].w=(int)e[i].w; side[i]=e[i].side; }
  size_t first=0; while(first<L.size()&&(i64)L[first].w*I_<=d0) first++;
  printf("  budget=%lld least=%lld kept=%zu first=%zu (%.0fs)\n",(long long)d0,(long long)least,L.size(),first,now()-t0); fflush(stdout);
  found_=false; vector<i64> tot(I_+2,0); atomic<size_t> nx(0); double t1=now(); atomic<int> done(0);
  par([&](int){ Ctx c; c.lz=new Lazy; c.lst.resize(I_+2); c.len.assign(I_+2,0); c.nodes.assign(I_+2,0); c.pick.assign(I_+1,zero());
    for(size_t i;(i=nx++)<first;){ if(found_) break; if(mir&&side[i]) continue; i64 w=L[i].w; c.lz->top=L.data(); c.lz->topn=L.size(); { Lev&M=c.lz->z[1]; M.n=0; M.from=i+1; M.avoid=L[i].m; M.end=false; }
      c.pick[0]=L[i].m; c.nodes[I_]++; if(I_==1){ lock_guard<mutex> g(mu_); if(!found_){found_=true;fam_=c.pick;} break; }
      rec(c,I_-1,1,L[i].m,Wtot-w);
      int dn=++done; if(now()-t1>60&&dn%100==0){ printf("    %d/%zu %.0fs\n",dn,first,now()-t1); fflush(stdout);} }
    lock_guard<mutex> g(mu_); for(size_t k=0;k<tot.size();k++) tot[k]+=c.nodes[k]; });
  printf("RESULT I=%d J=%d N=%d rulers=%zu %s %.0fs nodes",I_,J_,N_,nr,found_?"FOUND":"NONE",now()-t0); for(int k=I_;k>=1;k--) printf(" %lld",(long long)tot[k]); printf("\n");
  if(found_){ B un=zero(); bool ok=true; for(int i=0;i<I_;i++){ vector<int> v; for(int x=0;x<N_;x++) if(has(fam_[i],x)) v.push_back(x+1); ok&=(int)v.size()==J_&&!meet(un,fam_[i]); un=orr(un,fam_[i]); vector<char> d(200,0); for(size_t a=0;a<v.size();a++) for(size_t b=a+1;b<v.size();b++){ ok&=!d[v[b]-v[a]]; d[v[b]-v[a]]=1; } printf("   "); for(int x:v) printf(" %d",x); printf("\n"); } printf("  family %s\n",ok?"correct":"WRONG"); }
  fflush(stdout); return found_;
}
int main(int c,char**v){ TH=atoi(v[1]); bool mir=!strcmp(v[2],"mirror"); vector<Cell> z; int jm=3; for(int i=3;i+2<c;i+=3){ z.push_back({atoi(v[i]),atoi(v[i+1]),atoi(v[i+2])}); jm=max(jm,z.back().J); }
  lengths(jm-1); for(auto&x:z) solve(x,mir); }
