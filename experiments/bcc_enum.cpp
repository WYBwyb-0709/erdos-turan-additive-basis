// BCC-style depth-first enumeration of E(k) prefix polynomials.
//
// A = {0 = d_0 < d_1 < ... < d_n}, B[i] = #{(a,b) in A^2 : a+b = i}
// (ordered representation count).  E_n(k) requires B[i] > 0 for
// i = 0..d_n and max_i B[i] <= k.
//
// Pruning (BCC Lemma 2.6 / Lemma 3.1):
//   - next element gamma satisfies d_n < gamma <= min(phi, 2*d_n+1),
//     where phi is the first index > d_n with B[phi] = 0.
//   - after adding gamma, B_new[i] = B[i] + 2*[i-gamma in A] + [i = 2*gamma];
//     require B_new[i] > 0 for i <= gamma and B_new[i] <= k for i <= gamma.
//
// Additionally records the largest N such that some enumerated A subset [0,N]
// covers [0,N] with 1 <= B[i] <= k for all i <= N (GoodFinset for unordered
// bound M = floor(k/2) when k = 2M or k = 2M+1).

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <vector>
#include <string>

static constexpr int MAXD = 1024;
static int K;
static uint64_t A_BITS[(MAXD + 63) / 64];
static uint8_t B[MAXD + 1];
static uint64_t nodes = 0;
static int max_deg_seen = 0, max_len_seen = 0;
static int max_cover_N = 0;
static std::vector<int> best_A, best_cover_A;
static std::vector<int> cur_A;
static uint64_t progress_step = 1000000000ULL;

static inline bool inA(int x) {
    return (A_BITS[x >> 6] >> (x & 63)) & 1ULL;
}
static inline void setA(int x) { A_BITS[x >> 6] |= 1ULL << (x & 63); }
static inline void clrA(int x) { A_BITS[x >> 6] &= ~(1ULL << (x & 63)); }

static void record_cover(int deg) {
    int N = 0;
    while (N + 1 <= 2 * deg && B[N + 1] >= 1 && B[N + 1] <= K) ++N;
    if (N >= deg && N > max_cover_N) {
        max_cover_N = N;
        best_cover_A = cur_A;
    }
}

static void dfs2(int deg) {
    ++nodes;
    if (nodes % progress_step == 0) {
        fprintf(stderr, "[progress] nodes=%llu max_deg=%d max_len=%d max_cover_N=%d\n",
                (unsigned long long)nodes, max_deg_seen, max_len_seen, max_cover_N);
        fflush(stderr);
    }
    if (deg > max_deg_seen) max_deg_seen = deg;
    if ((int)cur_A.size() > max_len_seen) max_len_seen = (int)cur_A.size();
    record_cover(deg);

    int phi = 2 * deg + 2;
    for (int i = deg + 1; i <= 2 * deg + 1; ++i) {
        if (B[i] == 0) { phi = i; break; }
    }
    int hi = std::min(phi, 2 * deg + 1);
    if (hi > MAXD - 2) hi = MAXD - 2;

    for (int g = deg + 1; g <= hi; ++g) {
        bool ok = true;
        for (int i = deg + 1; i <= g && ok; ++i) {
            int add = (i - g >= 0 && inA(i - g)) ? 2 : 0;
            int v = (int)B[i] + add;
            if (v <= 0 || v > K) ok = false;
        }
        if (!ok) continue;
        for (int i = g + 1; i <= 2 * g && ok; ++i) {
            int add = inA(i - g) ? 2 : 0;
            if (i == 2 * g) add += 1;
            if ((int)B[i] + add > K) ok = false;
        }
        if (!ok) continue;

        int touched[MAXD + 1], adds[MAXD + 1], nt = 0;
        for (int i = g; i <= 2 * g; ++i) {
            int add = (i - g >= 0 && inA(i - g)) ? 2 : 0;
            if (i == 2 * g) add += 1;
            if (add) { touched[nt] = i; adds[nt] = add; ++nt; }
        }
        for (int t = 0; t < nt; ++t) B[touched[t]] += (uint8_t)adds[t];
        setA(g);
        cur_A.push_back(g);
        dfs2(g);
        cur_A.pop_back();
        clrA(g);
        for (int t = 0; t < nt; ++t) B[touched[t]] -= (uint8_t)adds[t];
    }
}

int main(int argc, char **argv) {
    K = (argc > 1) ? atoi(argv[1]) : 6;
    std::vector<int> prefix;
    if (argc > 2) {
        std::string arg = argv[2];
        size_t pos = 0;
        while (pos < arg.size()) {
            size_t comma = arg.find(',', pos);
            std::string tok = arg.substr(pos, comma == std::string::npos ? comma : comma - pos);
            if (!tok.empty()) prefix.push_back(atoi(tok.c_str()));
            if (comma == std::string::npos) break;
            pos = comma + 1;
        }
    }
    if (argc > 3) progress_step = strtoull(argv[3], nullptr, 10);

    std::memset(A_BITS, 0, sizeof(A_BITS));
    std::memset(B, 0, sizeof(B));

    if (prefix.empty()) {
        setA(0); B[0] = 1;
        if (K >= 2) { setA(1); B[1] = 2; B[2] = 1; }
        cur_A = {0};
        if (K >= 2) cur_A.push_back(1);
    } else {
        for (int a : prefix) {
            if (a < 0 || a > MAXD - 2 || inA(a)) {
                fprintf(stderr, "bad prefix element %d\n", a); return 1;
            }
            setA(a);
            cur_A.push_back(a);
        }
        std::sort(cur_A.begin(), cur_A.end());
        // Recompute B for this prefix.
        for (int a : cur_A)
            for (int b : cur_A)
                if (a + b <= MAXD) ++B[a + b];
        // Verify E condition up to last element.
        int deg = cur_A.back();
        for (int i = 0; i <= deg; ++i) {
            if (B[i] == 0 || B[i] > K) {
                fprintf(stderr, "prefix invalid at B[%d]=%d\n", i, (int)B[i]);
                return 2;
            }
        }
        for (int i = deg + 1; i <= 2 * deg; ++i) {
            if (B[i] > K) {
                fprintf(stderr, "prefix invalid at B[%d]=%d (beyond deg)\n", i, (int)B[i]);
                return 2;
            }
        }
    }
    printf("K=%d prefix=", K);
    for (int a : cur_A) printf("%d,", a);
    printf(" progress_step=%llu\n", (unsigned long long)progress_step);
    fflush(stdout);

    dfs2(cur_A.back());

    printf("RESULT K=%d prefix=", K);
    for (int a : cur_A) printf("%d,", a);
    printf(" nodes=%llu max_deg=%d max_len=%d max_cover_N=%d\n",
           (unsigned long long)nodes, max_deg_seen, max_len_seen, max_cover_N);
    printf("BEST_A:");
    for (int a : best_cover_A) printf(" %d", a);
    printf("\n");
    fflush(stdout);
    return 0;
}
