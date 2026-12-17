// Offline witness generator. Non-authoritative, replay.cpp rechecks its files.
// Reuse only the graph and triple builders from the preceding search.
#define main unused_search_main
#include "../proof/widths.cpp"
#undef main
static void check(bool q, const char *why){ if(!q) throw runtime_error(why); }
int main(int argc,char**argv) try {
    check(argc==7,"catalog L U band outputDir seed");
    init(argv[1]); init3();
    const int L=stoi(argv[2]),R=stoi(argv[3]),band=stoi(argv[4]);
    const string dir=string(argv[5])+"/";
    const unsigned salt=stoul(argv[6]);
    const int base=center-span;
    check(base>0 && n>0 && span>=8,"bad table");
    ofstream tail(dir+"tail.bin",ios::binary), out(dir+"prefix.txt");
    check(tail.good() && out.good(),"output error");
    for(Triple v:table){
        for(unsigned x:{v.a,v.b,v.c}){
            tail.put(char(x&255));tail.put(char(x>>8));
        }
    }
    tail.close();
    out<<"C1 "<<band<<" "<<n<<" "<<L<<" "<<R<<" "<<base<<" "<<table.size()<<"\n";
    const int chunk=min(180000,span/4);
    vector<int> order(n);
    iota(order.begin(),order.end(),0);
    sort(order.begin(),order.end(),[](int i,int j){return w[i]<w[j];});
    long long rows=0;
    for(int st=L;st<=R;st+=chunk){
        int hi=min(R,st+chunk-1);
        mt19937 rng(unsigned(st)^salt);
        vector<int> left(hi-st+1);
        iota(left.begin(),left.end(),st);
        vector<vector<int>> kept;
        for(int trial=0;trial<16000*64 && !left.empty();trial++){
            bitset<MAXN> avail;avail.set();
            int remain=st-center;
            vector<int> ids;
            for(int turn=0; remain>span-chunk && turn<25;turn++){
                int j;
                if(remain<int(w[order.back()])+span){
                    auto first=lower_bound(order.begin(),order.end(),remain-span+chunk,
                        [](int k,int r){return int(w[k])<r;});
                    auto last=upper_bound(order.begin(),order.end(),remain+span,
                        [](int r,int k){return r<int(w[k]);});
                    if(first==last)break;
                    j=first[rng()%(last-first)];
                }else j=rng()%n;
                if(!avail[j])continue;
                avail&=adj[j];remain-=int(w[j]);ids.push_back(j+1);
            }
            if(remain< -span||remain>span-chunk)continue;
            unsigned char ok[MAXN+1]={};
            for(int j=0;j<n;j++)ok[j+1]=avail[j];
            size_t k=0;
            for(int x:left){
                auto t=table.at(x-st+remain+span);
                if(!(ok[t.a]&ok[t.b]&ok[t.c]))left[k++]=x;
            }
            if(k!=left.size())kept.push_back(move(ids));
            left.resize(k);
        }
        if(!left.empty()){cerr<<"uncovered "<<left.size()<<" first="<<left[0]<<'\n';return 3;}
        out<<st<<" "<<hi<<" "<<kept.size()<<'\n';
        for(const auto &ids:kept){
            out<<ids.size();for(int j:ids)out<<" "<<j;out<<'\n';
        }
        rows+=kept.size();
    }
    out.close();check(tail.good() && out.good(),"short write");
    cout<<"prefixes="<<rows<<" table_length="<<table.size()<<'\n';
    return 0;
} catch(const exception& e){cerr<<e.what()<<'\n';return 2;}

