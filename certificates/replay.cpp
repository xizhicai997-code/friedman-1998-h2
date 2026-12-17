// Independent verifier for C1. Strips are derived in common.py. No search or PRNG.
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int MAXV=5010;
using Set=bitset<MAXV>;
struct Triple {int x,y,z;};
static void must(bool b,const string &s){if(!b)throw runtime_error(s);}
static int num(istream& f, int a, int b){
    long long x=0; must(bool(f>>x) && x>=a && x<=b,"numeric field out of range or missing");
    return int(x);
}
static int u16(istream& f){
    int a=f.get(),b=f.get();must(a>=0 && b>=0,"truncated triple");return a+256*b;
}
static void endOf(istream& f){f>>ws;must(f.eof(),"trailing data");}
int main(int argc,char**argv) try{
    must(argc==6,"catalog L U band dir");
    ifstream cat(argv[1]);const int L=stoi(argv[2]),R=stoi(argv[3]),band=stoi(argv[4]);
    const string dir=string(argv[5])+"/";
    ifstream f(dir+"prefix.txt"),g(dir+"tail.bin",ios::binary);
    must(cat&&f&&g,"missing file");
    string fmt;f>>fmt;must(fmt=="C1","format");
    num(f,band,band);int n=num(f,1,MAXV-1);num(f,L,L);num(f,R,R);
    long long base=num(f,1,2116000000);int len=num(f,1,960000);
    vector<long long> widths(n+1);vector<Set> clash(n+1);
    {
        unordered_map<int,vector<int>> own;
        for(int i=1;i<=n;i++){
            long long w=1;int k;
            while((k=num(cat,0,92))!=0){w*=k;must(w<=500000000,"bad width");}
            widths[i]=w;
            clash[i].set(i);
            string line;getline(cat,line);
            int used=0;long long s=0;
            for(char c:line+" "){
                if(c>='0'&&c<='9'){s=s*10+(c-'0');must(s<=w,"size overflow");}
                else {
                    must(c==' '||c=='\r',"bad catalog");
                    if(s){
                        auto &occ=own[int(s)];
                        for(int j:occ){clash[i].set(j);clash[j].set(i);}
                        occ.push_back(i);used++;s=0;
                    }
                }
            }
            must(used>0,"empty support");
        }
        endOf(cat);
    }
    int nonempty=0; vector<Triple> ts(len);
    for(int i=0;i<len;i++){
        int x=u16(g),y=u16(g),z=u16(g);ts[i]={x,y,z};
        if(!x&&!y&&!z)continue;
        must(x>0 && y>0 && z>0 && max({x,y,z})<=n,"triple id");
        must(!clash[x][y] && !clash[x][z] && !clash[y][z],"triple collision");
        must(widths[x]+widths[y]+widths[z]==base+i,"triple sum");nonempty++;
    }
    must(g.peek()==EOF,"tail trailing bytes");
    long long total=0,tries=0;int chunks=0,rows=0;
    vector<unsigned char> free(n+1);
    for(int next=L;next<=R;){
        int a=num(f,next,next),b=num(f,a,min(a+179999,R)),m=num(f,1,b-a+1);
        chunks++;rows+=m;vector<int> missing(b-a+1);
        iota(missing.begin(),missing.end(),a);
        for(int j=0;j<m;j++){
            Set bad; long long pre=0;
            int count=num(f,0,25);
            for(int k=0;k<count;k++){
                int id=num(f,1,n);must(!bad[id],"prefix collision");
                pre+=widths[id];bad|=clash[id];
            }
            must(a>=base+pre && b<base+pre+len,"prefix outside table");
            for(int id=1;id<=n;id++)free[id]=!bad[id];
            size_t p=0;tries+=missing.size();
            for(int x:missing){
                auto t=ts[size_t(x-pre-base)];
                if(!(free[t.x]&free[t.y]&free[t.z]))missing[p++]=x;
            }
            must(p<missing.size(),"redundant prefix");
            missing.resize(p);
        }
        if(!missing.empty())throw runtime_error("first uncovered width "+to_string(missing.front()));
        total+=b-a+1;next=b+1;
    }
    endOf(f);must(total==R-L+1,"wrong total");
    cout<<"{\"band\":"<<band<<",\"widths\":"<<total<<",\"chunks\":"<<chunks
        <<",\"prefixes\":"<<rows<<",\"triples\":"<<nonempty<<",\"lookup_count\":"<<tries<<"}\n";
    return 0;
}catch(const exception& e){cerr<<e.what()<<'\n';return 2;}

