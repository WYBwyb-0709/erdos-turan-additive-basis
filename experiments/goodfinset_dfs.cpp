// Exact DFS decision procedure for the Koenig finite interface:
//   does there exist A subset [0,N] with [0,N] subseteq A+A and
//   1 <= R_A(i) <= K for all i <= N ?   (K = 6  <==>  unordered r <= 3)
//
// This is the exact GoodFinset M N predicate (unlike bcc_enum.cpp which
// additionally enforces R_A(i) <= K for i > N, i.e. E(K) membership).
//
// Pruning (BCC Lemma 2.6 / Lemma 3.1, formalized in BCCPrefix.lean):
//   let phi = first index in (d, N] with B[phi] = 0 (or N+1 if none);
//   then the next element gamma must satisfy d < gamma <= min(phi, 2d+1, N).
// Early exit: as soon as phi = N+1 (all of [0,N] covered with B <= K), SAT.

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <algorithm>
#include <vector>
#include <string>

static constexpr int MAXN = 1024;
static int K, NT;
static uint64_t A_BITS[(MAXN + 63) / 64];
static uint8_t B[MAXN + 1];
static uint64_t nodes = 0;
static std::vector<int> cur_A, answer_A;
static bool found = false;
static uint64_t limit_nodes = 0; // 0 = unlimited

static inline bool inA(int x) {
    return (A_BITS[x >> 6] >> (x & 63)) & 1ULL;
}
static inline void setA(int x) { A_BITS[x >> 6] |= 1ULL << (x & 63); }
static inline void clrA(int x) { A_BITS[x >> 6] &= ~(1ULL << (x & 63)); }

static void dfs(int d) {
    if (found) return;
    ++nodes;
    if (limit_nodes && nodes >= limit_nodes) return;
    if (nodes % 100000000ULL == 0) {
        fprintf(stderr, "[progress] nodes=%llu d=%d |A|=%zu\n",
                (unsigned long long)nodes, d, cur_A.size());
        fflush(stderr);
    }
    // phi = first index in (d, NT] with B[phi] == 0
    int phi = NT + 1;
    for (int i = d + 1; i <= NT; ++i) {
        if (B[i] == 0) { phi = i; break; }
    }
    if (phi == NT + 1) { // all [0,NT] covered, B <= K maintained
        found = true;
        answer_A = cur_A;
        return;
    }
    // Complete lookahead pruning: phi (first uncovered index) must be
    // coverable by some FUTURE single element gamma <= 2d+1.  Any solution
    // A* superset F covering phi has a+b = phi with a,b in A*; since phi > d,
    // at least one of a,b is added after F, and the FIRST such added element
    // gamma has the other summand already in F (or gamma = phi/2).
    bool canCover = (phi % 2 == 0 && phi / 2 > d && phi / 2 <= 2 * d + 1 && phi / 2 <= NT);
    if (!canCover) {
        for (int a : cur_A) {
            int g = phi - a;
            if (g > d && g <= 2 * d + 1 && g <= NT) { canCover = true; break; }
        }
    }
    if (!canCover) return;

    int hi = std::min(phi, std::min(2 * d + 1, NT));
    for (int g = d + 1; g <= hi; ++g) {
        bool ok = true;
        int hi2 = std::min(2 * g, NT);
        // i in [d+1, g]: need 1 <= B_new[i] <= K
        for (int i = d + 1; i <= g && ok; ++i) {
            int add = (i - g >= 0 && inA(i - g)) ? 2 : 0;
            int v = (int)B[i] + add;
            if (v <= 0 || v > K) ok = false;
        }
        // i in [g+1, hi2]: need B_new[i] <= K
        for (int i = g + 1; i <= hi2 && ok; ++i) {
            int add = inA(i - g) ? 2 : 0;
            if (i == 2 * g) add += 1;
            if ((int)B[i] + add > K) ok = false;
        }
        if (!ok) continue;

        int touched[MAXN + 1], adds[MAXN + 1], nt = 0;
        for (int i = g; i <= hi2; ++i) {
            int add = (i - g >= 0 && inA(i - g)) ? 2 : 0;
            if (i == 2 * g) add += 1;
            if (add) { touched[nt] = i; adds[nt] = add; ++nt; }
        }
        for (int t = 0; t < nt; ++t) B[touched[t]] += (uint8_t)adds[t];
        setA(g); cur_A.push_back(g);
        dfs(g);
        cur_A.pop_back(); clrA(g);
        for (int t = 0; t < nt; ++t) B[touched[t]] -= (uint8_t)adds[t];
        if (found) return;
    }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s N [K] [prefix_csv] [node_limit]\n", argv[0]); return 1; }
    NT = atoi(argv[1]);
    K = (argc > 2) ? atoi(argv[2]) : 6;
    limit_nodes = (argc > 4) ? strtoull(argv[4], nullptr, 10) : 0;
    std::vector<int> prefix;
    if (argc > 3) {
        std::string arg = argv[3];
        size_t pos = 0;
        while (pos < arg.size()) {
            size_t cm = arg.find(',', pos);
            std::string tok = arg.substr(pos, cm == std::string::npos ? cm : cm - pos);
            if (!tok.empty()) prefix.push_back(atoi(tok.c_str()));
            if (cm == std::string::npos) break;
            pos = cm + 1;
        }
    }
    std::memset(A_BITS, 0, sizeof(A_BITS));
    std::memset(B, 0, sizeof(B));
    if (prefix.empty()) {
        setA(0); B[0] = 1; cur_A = {0};
        if (K >= 2) { setA(1); B[1] = 2; B[2] = 1; cur_A.push_back(1); }
    } else {
        for (int a : prefix) {
            if (a < 0 || a > NT || inA(a)) { fprintf(stderr, "bad prefix\n"); return 1; }
            setA(a); cur_A.push_back(a);
        }
        std::sort(cur_A.begin(), cur_A.end());
        for (int a : cur_A)
            for (int b : cur_A)
                if (a + b <= NT) ++B[a + b];
        int d = cur_A.back();
        for (int i = 0; i <= NT; ++i) {
            if (B[i] > K || (i <= d && B[i] == 0)) {
                fprintf(stderr, "prefix invalid at i=%d B=%d\n", i, (int)B[i]);
                return 2;
            }
        }
    }
    printf("CONFIG N=%d K=%d prefix=", NT, K);
    for (int a : cur_A) printf("%d,", a);
    printf(" limit=%llu\n", (unsigned long long)limit_nodes);
    fflush(stdout);
    dfs(cur_A.back());
    printf("RESULT N=%d K=%d sat=%d nodes=%llu", NT, K, (int)found,
           (unsigned long long)nodes);
    if (found) {
        printf(" A=");
        for (int a : answer_A) printf("%d,", a);
    }
    printf("\n");
    fflush(stdout);
    return 0;
}
