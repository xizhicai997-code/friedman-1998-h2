#include<bits/stdc++.h>
using namespace std;
using I=long long;
int n;constexpr int MAXN=5010;unsigned w[MAXN];bitset<MAXN> adj[MAXN];
void init(string name){
 ifstream f(name); string line;
 unordered_map<int,vector<int>> holders;
 while(getline(f,line)){
  istringstream in(line);int a;
  if(n>=MAXN-1)abort(); w[n]=1;while(in>>a&&a)w[n]*=a;
  adj[n].set();
  while(in>>a){auto& h=holders[a]; for(int j:h){adj[n].reset(j);adj[j].reset(n);}h.push_back(n);}
  adj[n].reset(n);
  n++;
 }
}

// Entry zero means no witness. Actual vertex numbers are stored plus one.
struct Triple{uint16_t a,b,c;};
vector<Triple> table;
int center,span;
void init3(){
    vector<int> ord(n);
    iota(ord.begin(),ord.end(),0);
    sort(ord.begin(),ord.end(),[](int i,int j){return w[i]<w[j];});
    if(n==0)abort();
    center=3*w[ord[n/2]];
    span=int(min<unsigned long long>(480000ULL,(unsigned long long)(w[ord.back()]-w[ord.front()])*55ULL/100ULL));
    if(span<8)abort();
    table.resize(span*2);
    int m=0;
    mt19937 gen(99);
    vector<int> pr=ord; vector<int> deg(n);
    for(int i:ord)deg[i]=adj[i].count();
    sort(pr.begin(),pr.end(),[&](int i,int j){return deg[i]>deg[j];});
    for(int id=0;id<n;id++){
      int i=pr[id];
      if(m>=int(table.size()*0.81))break;
      for(int jj=id+1;jj<n;jj++){int j=pr[jj];
       if(!adj[i][j])continue;
       int r=center-span-int(w[i])-int(w[j]);
       auto lo=lower_bound(ord.begin(),ord.end(),r,[](int k,int r){return int(w[k])<r;});
       for(auto it=lo;it!=ord.end();++it){
          int k=*it,d=int(w[k])-r;
          if(d>=span*2)break;
          if(adj[i][k]&&adj[j][k]){
             if(!table[d].a)m++;
             else if(gen()%8)continue;
             table[d]={(uint16_t)(i+1),(uint16_t)(j+1),(uint16_t)(k+1)};
          }
       }
      }
    }
    cerr<<"n="<<n<<" center="<<center<<" span="<<span<<" density="<<m/double(2*span)<<" sec "<<clock()/1000.0<<endl;
}
// At each step the prefix is a clique. free is the intersection
// of the adjacency lists of its vertices. A stored triple is also a
// clique. Remove a width only on witnessing both cross compatibility
// and exact equality of the sum. Search order cannot certify a miss.
int scan(int L,int R,int T,int threads){
 if(L<1||L>R||R>2116000000)abort(); int chunk=min(180000,span/4);long long ticks=0;
 int failed=0,peak=0;
 #pragma omp parallel for num_threads(threads) schedule(dynamic) reduction(+:failed,ticks) reduction(max:peak)
 for(int st=L;st<=R;st+=chunk){
  int hi=min(R,st+chunk-1);
  mt19937 rng(st);
  vector<int> left(hi-st+1);
  iota(left.begin(),left.end(),st);
  vector<int> ord(n);iota(ord.begin(),ord.end(),0);
  sort(ord.begin(),ord.end(),[](int i,int j){return w[i]<w[j];});
  int tries=0;
  unsigned char ok[MAXN+1]={};
  for(int seed=0;seed<T*64 && !left.empty()&&tries<T;seed++){
   bitset<MAXN> free;free.set();
   int remain=st-center; long long prefix=0;
   int count=0;
   while(remain>span-chunk &&count++<25){
     int j;
     if(remain<int(w[ord.back()])+span){
       auto first=lower_bound(ord.begin(),ord.end(),remain-span+chunk,[](int k,int r){return int(w[k])<r;});
       auto last=upper_bound(ord.begin(),ord.end(),remain+span,[](int r,int k){return r<int(w[k]);});
       if(first==last)break;
       j=first[rng()%(last-first)];
     }else j=rng()%n;
     if(!free[j])continue;
     free&=adj[j]; remain-=int(w[j]);prefix+=w[j];
   }
   if(remain< -span||remain>span-chunk)continue;
   for(int j=0;j<n;j++)ok[j+1]=free[j];
   tries++; ticks+=left.size();size_t k=0;
   for(int x:left){
     auto v=table.at(x-st+remain+span);
     if(!(ok[v.a]&ok[v.b]&ok[v.c])) {
         left[k++]=x;
     }else{
         int a=v.a-1,b=v.b-1,c=v.c-1;
         if(!adj[a][b]||!adj[b][c]||!adj[c][a]) abort();
         if((long long)prefix+w[a]+w[b]+w[c]!=x)abort();
     }
   }
   left.resize(k);
  }
  peak=max(peak,tries);
  failed+=int(left.size());
 }
 cerr<<L<<".."<<R<<" errors "<<failed<<" peak "<<peak<<" attempts "<<ticks/double(R-L+1)<<" sec "<<clock()/1000.0<<endl;
 return failed;
}
int main(int argc,char**argv){
 if(argc!=6) return 2;
 init(argv[1]);init3();
 return !!scan(atoi(argv[2]),atoi(argv[3]),atoi(argv[4]),atoi(argv[5]));
}
