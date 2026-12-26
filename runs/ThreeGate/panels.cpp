#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using U = std::uint64_t;
using Col = std::uint32_t;
constexpr U bit(int i) { return U{1} << i; }

static U mix(U x) {
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static U decoration(U w, U x, U z) {
    U s = w ^ 0x6a09e667f3bcc909ULL;
    U lo = mix(s), hi = mix(s + 0x9e3779b97f4a7c15ULL);
    auto next = [&]() {
        U out = std::rotl(lo + hi, 17) + lo;
        hi ^= lo;
        lo = std::rotl(lo, 49) ^ hi ^ (hi << 21);
        hi = std::rotl(hi, 28);
        return out >> 32;
    };
    auto oddWord = [&]() {
        U upper = next() << 32;
        // nextLongJ adds a sign-extended low word.
        return (upper + U(std::int32_t(next()))) | 1;
    };
    U a = oddWord();
    U b = oddWord();
    return w ^ (16 * (a*x + b*z));
}

// One row per set T of cleared high bits. A column packs all 32 low suffixes.
struct Batch {
    static constexpr int width = 64;
    Col col[64][width] = {};
    void fill(int row, U zeros, U x, U z) {
        for (int k=0; k<32; ++k) {
            U obs = decoration(~(zeros | k), x, z);
            for (; obs; obs &= obs-1) col[std::countr_zero(obs)][row] |= Col{1} << k;
        }
    }
};

using Layer = std::vector<Batch>;
using Tables = std::array<Layer,4>;

static Tables build(U x, U z, bool triples) {
    Tables layers;
    std::array<int,4> count{};
    auto add = [&](U mask) {
        int i = std::popcount(mask);
        int row = count[i]++ % Batch::width;
        if (!row) layers[i].emplace_back();
        layers[i].back().fill(row, mask, x, z);
    };
    add(0);
    for (int i=5; i<64; ++i) {
        add(bit(i));
        for (int j=5; j<i; ++j) {
            add(bit(i)|bit(j));
            if (triples)
                for (int k=5; k<j; ++k) add(bit(i)|bit(j)|bit(k));
        }
    }
    // Unused rows have one pattern. Pad with copies of a real row instead.
    for (int i=0; i<4; ++i)
        for (int k=count[i]%Batch::width; k && k<Batch::width; ++k)
            for (auto& col : layers[i].back().col) col[k] = col[0];

    return layers;
}

template<int g> static inline int patterns(Col a, Col b, Col c, Col d) {
    int n = 0;
    for (Col x : {a,~a}) for (Col y : {b,~b}) for (Col z : {c,~c}) {
        Col s = x & y & z;
        if constexpr (g == 3) n += s != 0;
        else n += ((s & d) != 0) + ((s & ~d) != 0);
    }
    return n;
}

template<int g>
static int minimum(const Layer& layer, int a, int b, int c, int d) {
    int m = 1 << g;
    for (const Batch& t : layer) {
        #pragma omp simd reduction(min:m)
        for (int k=0; k<Batch::width; ++k)
            m = std::min(m, patterns<g>(t.col[a][k],t.col[b][k],t.col[c][k],t.col[d][k]));
    }
    return m;
}

template<int g> static bool verify(const Tables& layers) {
    int worst = 1 << (2*g), total = 0;
    #pragma omp parallel for schedule(dynamic) reduction(min:worst) reduction(+:total)
    for (int a=0; a<64; ++a)
        for (int b=0; b<a; ++b)
            for (int c=0; c<b; ++c)
                for (int d=0; d<(g==3 ? 1 : c); ++d) {
                    ++total;
                    int n = 1, choose = 1; // T = H contributes at least one pattern.
                    for (int i=0; i<g; ++i) {
                        n += choose * minimum<g>(layers[i],a,b,c,d);
                        choose = choose*(g-i)/(i+1);
                    }
                    worst = std::min(worst,n);
                }
    std::cout << g << " gates, " << total << " projections, incidence bound " << worst
              << ", overlap >= " << (worst + (1<<g) - 1)/(1<<g) << '\n';
    return worst > (1 << (2*g-1));
}

using Triple = std::array<int,3>;

// For every pairing and choice of f_i(q) = gate_i(q,0), force all three guesses high.
static bool force(U x, U z, Triple h, Triple q) {
    std::array<U,256> obs;
    for (int r=0; r<256; ++r) {
        U t = r & 31;
        for (int i=0; i<3; ++i) if (r & (32<<i)) t |= bit(h[i]);
        obs[r] = decoration(~t,x,z);
    }
    do {
        for (int f=0; f<64; ++f) {
            bool found = false;
            for (int r=0; r<256 && !found; ++r) {
                int zeros = 0;
                for (int i=0; i<3; ++i) {
                    int v = (obs[r] >> q[i]) & 1;
                    zeros |= ((f >> (2*i+v)) & 1) << i;
                }
                found = zeros == (r >> 5);
            }
            if (!found) return false;
        }
    } while (std::next_permutation(q.begin(),q.end()));
    return true;
}

// Intersect the eight pattern masks for T contained in each high triple H.
static bool sharp(const Tables& layers, U x, U z) {
    int exceptions = 0, failed = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:exceptions,failed)
    for (int a=0; a<64; ++a) for (int b=0; b<a; ++b) for (int c=0; c<b; ++c) {
        auto seen = [&](int level, int r) {
            const auto& p = layers[level][r / Batch::width].col;
            r %= Batch::width;
            Col u=p[a][r], v=p[b][r], w=p[c][r];
            int mask=0;
            for (Col i : {u,~u}) for (Col j : {v,~v}) for (Col k : {w,~w})
                mask = 2*mask + ((i & j & k) != 0);
            return mask;
        };
        int one[64], two[64][64], pairs=0, triples=0;
        int init = seen(0,0);
        for (int i=5; i<64; ++i) {
            one[i] = init & seen(1,i-5);
            for (int j=5; j<i; ++j) {
                two[i][j] = one[i] & one[j] & seen(2,pairs++);
                for (int k=5; k<j; ++k) {
                    if (two[i][j] & two[i][k] & two[j][k] & seen(3,triples++)) continue;
                    ++exceptions;
                    failed += !force(x,z,{i,j,k},{c,b,a});
                }
            }
        }
    }
    std::cout << "Full overlap exceptions " << exceptions << ", failed pairing checks " << failed << '\n';
    return exceptions < 57 && !failed;
}

static bool parse(std::string_view s, int64_t& v) {
    auto end = s.data() + s.size();
    auto [p,ec] = std::from_chars(s.data(),end,v);
    return ec == std::errc{} && p == end;
}

int main(int argc, char** argv) {
    int64_t x,z;
    std::string_view mode = argc==4 ? argv[3] : "3";
    if ((argc!=3 && argc!=4) || !parse(argv[1],x) || !parse(argv[2],z) ||
        (mode!="3" && mode!="4" && mode!="sharp")) {
        std::cerr << "Usage: panels X Z [3|4|sharp]\n";
        return 2;
    }
    auto layers = build(x,z,mode!="3");
    if (mode=="4") return !verify<4>(layers);
    return !(verify<3>(layers) && (mode!="sharp" || sharp(layers,x,z)));
}
