// Degree-aware endpoint-prefix search for a graceful graph. A surviving leaf is
// only a possible ruler. Absence of leaves excludes all such graphs.
#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>

using Bits = std::bitset<192>;
struct State {
    Bits marks, reflected, distances;
    int count = 0;
};

struct Search {
    int n, length, degree;
    std::uint64_t limit, visits = 0, leaves = 0, capacity = 0, endpoints = 0, split = 0;
    bool stopped = false;
    std::string prefix;

    void add(State &s, int p) const {
        s.distances |= (s.marks >> p) | (s.reflected >> (length - p));
        s.marks.set(p);
        s.reflected.set(length - p);
        ++s.count;
    }

    // A future mark can cover at most degree missing distances. At most its
    // distinct gaps to old marks can use an old endpoint. Each of the other
    // missing distances will consume TWO of the available future incidences.
    bool cross_capacity(const State &s, int pos, int r, int missing) const {
        std::array<int, 32> available{};
        int candidates = 0;
        int best_sum = 0;
        for (int p = pos; p <= length - pos; ++p) {
            const Bits cross = (s.marks >> p) | (s.reflected >> (length - p));
            const int old = std::min(degree, int((cross & ~s.distances).count()));
            if (std::min(degree, old + r - 1) + (r - 1) * degree < missing) continue;
            ++candidates;
            if (old > available[r-1]) {
                best_sum += old - available[r-1];
                available[r-1] = old;
                for (int j = r-1; j > 0 && available[j] > available[j-1]; --j)
                    std::swap(available[j], available[j-1]);
            }
        }
        if (candidates < r) return false;
        return missing <= best_sum + r * (r-1) / 2 &&
               2 * missing <= best_sum + degree * r;
    }

    void run(const State &s, int pos, bool symmetric) {
        if (stopped) return;
        if (++visits >= limit) {stopped = true; return;}
        const int r = n - s.count;
        const int missing = length + 1 - s.distances.count();
        if (missing == 0) {++leaves; return;}
        if (r == 0 || 2 * pos > length || r > length - 2 * pos + 1) return;
        if (missing > degree * r || missing > r * s.count + r * (r-1) / 2) {++capacity; return;}
        if (r <= 6 && !cross_capacity(s, pos, r, missing)) {++endpoints; return;}
        // Each decision concerns positions pos and length-pos. The only new
        // realizations of the gap length-pos use one of those positions.
        int requested = pos <= int(prefix.size()) ? prefix[pos-1]-'0' : -1;
        if (requested == -1 && pos == int(prefix.size())+1) ++split;
        for (int mode : {3, 1, 2, 0}) {
            if (requested != -1 && mode != requested) continue;
            if (mode == 0 && !s.distances[length-pos]) continue;
            if (mode == 2 && symmetric) continue;
            if (mode >= 2 && 2 * pos == length) continue;
            if (mode == 3 && r < 2) continue;
            State t = s;
            if (mode & 1) add(t,pos);
            if (mode & 2) add(t,length-pos);
            run(t, pos+1, symmetric && (mode == 0 || mode == 3));
        }
    }
};

int main(int argc, char **argv) {
    if (argc < 3) {std::cerr << "usage: prefix V L [node limit] [fixed prefix (0,1=L,2=R,3=both)] [degree]\n"; return 2;}
    const int n=std::atoi(argv[1]), l=std::atoi(argv[2]);
    const int deg = argc > 5 ? std::atoi(argv[5]) : 15;
    if (n < 2 || n > 32 || l < 2 || l >= 192 || deg < 0 || deg >= n) return 2;
    std::uint64_t limit = argc > 3 ? std::stoull(argv[3]) : UINT64_MAX;
    Search h{n,l,deg,limit};
    if (argc > 4) h.prefix=argv[4];
    State s;
    s.distances.set(0);
    h.add(s,0); h.add(s,l);
    const auto start=std::chrono::steady_clock::now();
    h.run(s,1,true);
    double sec=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout << "v="<<n<<" length="<<l<<" prefix="<<h.prefix<<" complete="<<!h.stopped<<" nodes="<<h.visits
              <<" degree_count_prunes="<<h.capacity<<" endpoint_prunes="<<h.endpoints
              <<" leaves="<<h.leaves<<" seconds="<<sec<<'\n';
}
