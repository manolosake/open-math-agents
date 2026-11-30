#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

// Independent diagonal sweep. Each side is the set of unmatched old vertices in its last ten slots.
// Source and target orbits are reduced by exchanging rows and columns.
int main(int argc, char** argv) {
    if (argc!=3) return 1;
    const int terms=std::stoi(argv[1]);
    std::ofstream out(argv[2]);
    constexpr int width=10, size=1<<width, prime=65521;
    std::vector<int> index(size*size,-1);
    std::vector<std::pair<int,int>> pairs;
    for (int a=0; a<size; ++a) for (int b=a; b<size; ++b) {
        if (__builtin_popcount((unsigned)a)!=__builtin_popcount((unsigned)b)) continue;
        index[a*size+b]=index[b*size+a]=pairs.size();
        pairs.emplace_back(a,b);
    }
    if (pairs.size()!=92890 || !out) return 2;
    std::vector<std::vector<std::pair<int,int>>> options(size);
    for (int mask=0; mask<size; ++mask) {
        if (!(mask & (size/2))) options[mask].emplace_back((mask<<1)%size,1); // no old endpoint consumed: the opposite new vertex is left open
        for (int j=0;j<width;++j) if (mask & (1<<j)) {
            int left=mask^(1<<j);
            if (left & (size/2)) continue;
            options[mask].emplace_back((left<<1)%size,0);
        }
    }
    std::vector<int> offset={0}, destinations;
    for (auto [a,b]:pairs) {
        for (auto [oldA,openNewCol]:options[a]) for (auto [oldB,openNewRow]:options[b]) {
            int dst=index[(oldA|openNewRow)*size+(oldB|openNewCol)];
            if (dst<0) return 3;
            destinations.push_back(dst);
        }
        offset.push_back(destinations.size());
    }
    std::vector<uint32_t> count(pairs.size()), next(pairs.size());
    count[0]=1;
    for (int n=0;n<terms;++n) {
        out<<count[0]<<'\n';
        if (n%20000==0) {out.flush(); std::cerr<<n<<'\n';}
        // Backward length dynamic program: number of ways from each given state to empty.
        for (int i=0;i<(int)pairs.size();++i) {
            unsigned sum=0;
            for (int j=offset[i];j<offset[i+1];++j) sum+=count[destinations[j]];
            next[i]=sum%prime;
        }
        count.swap(next);
    }
    return out ? 0:1;
}
