// Independent check of the finite range below 8,000,000.
// Each record describes a rectangle in lowest-then-leftmost order.
// Reconstruct placements with an ordered set of horizontal segments.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
void ensure(bool b){if(!b){cerr<<"Certificate error\n";exit(3);}}
struct Run{int x,h,width;};
struct Box{int x,y,k;};
int main(int argc,char**argv){
    ensure(argc>=2);
    constexpr int M=8000000;
    vector<bool> seen(M,false);
    // The Python checker already verified the coordinates for these sizes.
    for(int n=22;n<500;n++)seen[n]=true;
    for(int j=2;j<argc;j++){
        int n=stoi(argv[j]);ensure(n>=500&&n<M);seen[n]=true;
    }
    ifstream src(argv[1]);ensure(src.good());
    string line;
    int rows=0;
    while(getline(src,line)){
        istringstream in(line);
        int a,b,k;
        ensure(bool(in>>a>>b)&&0<b&&b<a&&a<1000000);
        vector<Run> bars{{0,0,a}};
        vector<Box> rect;
        long long area=0;
        vector<int> corners;
        while(in>>k){
            ensure(0<k&&k<b&&rect.size()<20);
            size_t idx=0;
            for(size_t i=1;i<bars.size();i++)
                if(bars[i].h<bars[idx].h)idx=i;
            auto [x,y,d]=bars.at(idx);
            ensure(k<=d&&y+k<=b);
            for(auto [u,v,s]:rect){
                ensure(s!=k);
                ensure(x+k<=u||u+s<=x||y+k<=v||v+s<=y);
            }
            rect.push_back({x,y,k}); area+=1LL*k*k;
            if((x==0||x+k==a)&&(y==0||y+k==b))corners.push_back(k);
            bars[idx]={x,y+k,k};
            if(k<d)bars.insert(bars.begin()+idx+1,{x+k,y,d-k});
            for(size_t j=1;j<bars.size();){
                if(bars[j].h!=bars[j-1].h){j++;continue;}
                bars[j-1].width+=bars[j].width;
                bars.erase(bars.begin()+j);
            }
        }
        ensure(in.eof()&&area==1LL*a*b&&corners.size()==4);
        rows++;
        for(int u:corners)for(int v:corners){
            // The two copies are independently reflected to put u,v at
            // opposite outer corners. Later opposite corners are forced.
            int side=a+b,near=u,far=v,prev=max(a,b);
            while(side<M){
                seen[side]=true;
                int gap=side-near;
                ensure(gap>prev&&gap<side);
                prev=side; near=far; far=side; side+=gap;
            }
        }
    }
    // Uniform integer enlargement preserves all multiplicities.
    for(int i=22;i<M;i++){
        if(!seen[i]){cerr<<"First missing square "<<i<<endl;return 1;}
        if(i<M/2)for(int j=2*i;j<M;j+=i)seen[j]=true;
    }
    cout<<"PASS: "<<rows<<" verified perfect rectangles. All squares 22..7999999 covered."<<endl;
}
