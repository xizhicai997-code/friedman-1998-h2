"""Build untrusted candidate witnesses for the small square check from the original catalogue."""
from pathlib import Path
import lzma,os,shutil,subprocess
here=Path(__file__).resolve().parent
src=here.parents[1]/'proof'
scratch=here.parent.parent/'work'/'lean'/'cases'
scratch.mkdir(parents=True,exist_ok=True)
cpp=(src/'small.cpp').read_text(encoding='utf-8')
cpp=cpp[:cpp.index('    // Uniform integer enlargement')]
cpp=cpp.replace('    int rows=0;',"""    ofstream out("choices.txt");
    vector<int> factor(M);
    for(int i=2;i*i<M;i++)if(!factor[i])
        for(int n=i*i;n<M;n+=i)if(!factor[n])factor[n]=i;
    int rows=0;""")
cpp=cpp.replace('while(side<M){','''int reps=0;
            while(side<M){
                if(!seen[side] && !factor[side]){
                    out<<side<<" "<<a<<" "<<b<<" "<<u<<" "<<v<<" "<<reps;
                    for(auto t:rect)out<<" "<<t.x<<" "<<t.y<<" "<<t.k;
                    out<<"\\n";
                }
                reps++;''')
cpp+='''    for(int i=500;i<M;i++){
        if(factor[i]==0 && !seen[i]){cerr<<"missing "<<i<<endl;return 1;}
    }
    ofstream bin("factor.bin",ios::binary);
    bin.write((const char*)factor.data(),M*sizeof(int));
    cout<<"Read "<<rows<<" rectangle records."<<endl;
}
'''
(scratch/'find.cpp').write_text(cpp,encoding='utf-8')
with lzma.open(src/'rectangles.txt.xz') as rd,(scratch/'rectangles.txt').open('wb') as wr:shutil.copyfileobj(rd,wr)
exe='find.exe' if os.name=='nt' else 'find'
subprocess.run(['g++','-O3','-std=c++17','find.cpp','-o',exe],check=True,cwd=scratch)
import json
gaps=json.load(lzma.open(src/'bands.json.xz'))[1]
subprocess.run([str(scratch/exe),'rectangles.txt',*gaps.keys()],check=True,cwd=scratch)
print((scratch/'choices.txt').stat().st_size)

