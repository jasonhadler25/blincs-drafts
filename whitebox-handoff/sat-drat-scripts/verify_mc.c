#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

static inline uint32_t rotl32(uint32_t x, int n) { return (x << n) | (x >> (32 - n)); }
static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static uint64_t rng_s = 0x9e3779b97f4a7c15ULL;
static inline uint32_t xorshift32(void) {
    uint64_t x = rng_s;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_s = x;
    return (uint32_t)((x * 0x2545F4914F6CDD1DULL) >> 32);
}

static void qr_chacha(uint32_t v[16], int a, int b, int c, int d) {
    v[a] += v[b]; v[d] = rotl32(v[d] ^ v[a], 16);
    v[c] += v[d]; v[b] = rotl32(v[b] ^ v[c], 12);
    v[a] += v[b]; v[d] = rotl32(v[d] ^ v[a], 8);
    v[c] += v[d]; v[b] = rotl32(v[b] ^ v[c], 7);
}
static void qr_blake(uint32_t v[16], int a, int b, int c, int d) {
    v[a] += v[b]; v[d] = rotr32(v[d] ^ v[a], 16);
    v[c] += v[d]; v[b] = rotr32(v[b] ^ v[c], 12);
    v[a] += v[b]; v[d] = rotr32(v[d] ^ v[a], 8);
    v[c] += v[d]; v[b] = rotr32(v[b] ^ v[c], 7);
}
static void qr_fb3(uint32_t v[16], int a, int b, int c, int d, uint32_t mx, uint32_t my) {
    v[a] += v[b] + mx; v[d] = rotr32(v[d] ^ v[a], 16);
    v[c] += v[d];      v[b] = rotr32(v[b] ^ v[c], 12);
    v[a] += v[b] + my; v[d] = rotr32(v[d] ^ v[a], 8);
    v[c] += v[d];      v[b] = rotr32(v[b] ^ v[c], 7);
}

static const int COL[4][4]  = {{0,4,8,12},{1,5,9,13},{2,6,10,14},{3,7,11,15}};
static const int DIAG[4][4] = {{0,5,10,15},{1,6,11,12},{2,7,8,13},{3,4,9,14}};
static const int PERM[16]   = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};

static void run_m0(uint32_t v[16], int rounds, int is_chacha) {
    for (int r = 0; r < rounds; r++) {
        const int (*q)[4] = (r % 2 == 0) ? COL : DIAG;
        for (int i = 0; i < 4; i++) {
            if (is_chacha) qr_chacha(v, q[i][0], q[i][1], q[i][2], q[i][3]);
            else           qr_blake (v, q[i][0], q[i][1], q[i][2], q[i][3]);
        }
    }
}

static void run_fb3(uint32_t v[16], const uint32_t m_in[16], int full_rounds) {
    uint32_t m[16], tmp[16];
    memcpy(m, m_in, sizeof(m));
    for (int r = 0; r < full_rounds; r++) {
        for (int i = 0; i < 4; i++) qr_fb3(v, COL[i][0], COL[i][1], COL[i][2], COL[i][3], m[2*i], m[2*i+1]);
        for (int i = 0; i < 4; i++) qr_fb3(v, DIAG[i][0], DIAG[i][1], DIAG[i][2], DIAG[i][3], m[8+2*i], m[8+2*i+1]);
        for (int i = 0; i < 16; i++) tmp[i] = m[PERM[i]];
        memcpy(m, tmp, sizeof(m));
    }
}

static inline int parity_dot(const uint32_t a[16], const uint32_t b[16]) {
    uint32_t x = 0;
    for (int i = 0; i < 16; i++) x ^= (a[i] & b[i]);
    return __builtin_parity(x);
}

static void test_diff_m0(const char *name, int rounds, int is_chacha, int pred_w,
                         const uint32_t din[16], const uint32_t dout[16], int N) {
    int hits = 0;
    for (int t = 0; t < N; t++) {
        uint32_t v1[16], v2[16];
        for (int i = 0; i < 16; i++) { v1[i] = xorshift32(); v2[i] = v1[i] ^ din[i]; }
        run_m0(v1, rounds, is_chacha);
        run_m0(v2, rounds, is_chacha);
        int ok = 1;
        for (int i = 0; i < 16; i++) if ((v1[i] ^ v2[i]) != dout[i]) { ok = 0; break; }
        hits += ok;
    }
    double emp = (double)hits / N;
    double log_emp = hits > 0 ? -log2(emp) : 99.0;
    printf("[MC DIFF] %-22s pred=2^-%2d | hits=%7d/%d -> emp=2^-%.2f (ratio=%.2f)\n",
           name, pred_w, hits, N, log_emp, emp * (double)(1ULL << pred_w));
}

static void test_lin_m0(const char *name, int rounds, int is_chacha, int pred_w,
                        const uint32_t gin[16], const uint32_t gout[16], int N) {
    long long sum = 0;
    for (int t = 0; t < N; t++) {
        uint32_t v[16], v0[16];
        for (int i = 0; i < 16; i++) v0[i] = v[i] = xorshift32();
        run_m0(v, rounds, is_chacha);
        int par = parity_dot(gin, v0) ^ parity_dot(gout, v);
        sum += par ? -1 : 1;
    }
    double cor = fabs((double)sum / N);
    double log_cor = cor > 0 ? -log2(cor) : 99.0;
    printf("[MC LIN ] %-22s pred=2^-%2d | sum=%+8lld/%d -> |cor|=2^-%.2f (ratio=%.2f)\n",
           name, pred_w, sum, N, log_cor, cor * (double)(1ULL << pred_w));
}

static void test_diff_fb3(const char *name, int full_rounds, int pred_w,
                          const uint32_t din[16], const uint32_t dm[16], int N) {
    /* Measure exact output-difference hull probability? Wait: just check output diff distribution or
       verify the SAT trail's actual weight by checking the exact input pair! */
    /* Actually count how many trials produce the MOST FREQUENT output diff — wait, for R=1/2
       with pred_w <= 1, we know prob >= 2^-1 so we can just compare with the first trial's output or
       check top-1 collision among trials! Even cleaner: verify exact din+dm has prob >= 2^-pred_w! */
    int hits = 0;
    uint32_t ref[16];
    /* Find most common output diff across 100 samples first */
    uint32_t cands[32][16]; int cnts[32] = {0}; int nc = 0;
    for (int t = 0; t < 200; t++) {
        uint32_t v1[16], v2[16], m1[16], m2[16];
        for (int i = 0; i < 16; i++) {
            v1[i] = xorshift32(); v2[i] = v1[i] ^ din[i];
            m1[i] = xorshift32(); m2[i] = m1[i] ^ dm[i];
        }
        run_fb3(v1, m1, full_rounds);
        run_fb3(v2, m2, full_rounds);
        uint32_t d[16]; for (int i = 0; i < 16; i++) d[i] = v1[i] ^ v2[i];
        int found = -1;
        for (int c = 0; c < nc; c++) if (memcmp(cands[c], d, sizeof(d)) == 0) { found = c; break; }
        if (found >= 0) cnts[found]++;
        else if (nc < 32) { memcpy(cands[nc], d, sizeof(d)); cnts[nc++] = 1; }
    }
    int best = 0; for (int c = 1; c < nc; c++) if (cnts[c] > cnts[best]) best = c;
    memcpy(ref, cands[best], sizeof(ref));
    for (int t = 0; t < N; t++) {
        uint32_t v1[16], v2[16], m1[16], m2[16];
        for (int i = 0; i < 16; i++) {
            v1[i] = xorshift32(); v2[i] = v1[i] ^ din[i];
            m1[i] = xorshift32(); m2[i] = m1[i] ^ dm[i];
        }
        run_fb3(v1, m1, full_rounds);
        run_fb3(v2, m2, full_rounds);
        int ok = 1;
        for (int i = 0; i < 16; i++) if ((v1[i] ^ v2[i]) != ref[i]) { ok = 0; break; }
        hits += ok;
    }
    double emp = (double)hits / N;
    printf("[MC fB3 ] %-22s pred=2^-%2d | hits=%7d/%d -> emp=2^-%.2f\n",
           name, pred_w, hits, N, hits > 0 ? -log2(emp) : 99.0);
}

int main(void) {
    const int N = 1 << 20; /* 1,048,576 random trials per characteristic */

    /* 1. ChaCha DIFF r=1, 2, 3 */
    uint32_t cc_d1_in[16] = {0,0,0,0, 0x80000000,0,0,0, 0,0,0,0, 0x80008000,0,0,0};
    uint32_t cc_d1_out[16]= {0x80000000,0,0,0, 0x40,0,0,0, 0x80000000,0,0,0, 0,0,0,0};
    test_diff_m0("ChaCha DIFF r=1", 1, 1, 0, cc_d1_in, cc_d1_out, N);

    uint32_t cc_d2_in[16] = {0x80000000,0x80000000,0,0, 0x80000000,0,0,0, 0x80800000,0x80000000,0,0, 0x80,0x80008000,0,0};
    uint32_t cc_d2_out[16]= {0,0x80000000,0,0, 0,0,0x4000,0, 0,0,0,0x80, 0x80,0,0,0};
    test_diff_m0("ChaCha DIFF r=2", 2, 1, 2, cc_d2_in, cc_d2_out, N);

    uint32_t cc_d3_in[16] = {0x00080000,0x80008000,0x80000000,0, 0x80080000,0x80008000,0,0,
                             0x80000000,0x80808080,0x80000000,0, 0x80000000,0x00800080,0x80008000,0};
    uint32_t cc_d3_out[16]= {0,0,0x88000000,0, 0,0,0x40404404,0, 0,0,0x00808088,0, 0,0,0x00800088,0};
    test_diff_m0("ChaCha DIFF r=3", 3, 1, 12, cc_d3_in, cc_d3_out, N * 4);

    /* 2. BLAKE(m=0) DIFF r=1, 2, 3 */
    uint32_t bk_d1_in[16] = {0,0,0,0, 0x80000000,0,0,0, 0,0,0,0, 0x80008000,0,0,0};
    uint32_t bk_d1_out[16]= {0x80000000,0,0,0, 0x01000000,0,0,0, 0x80000000,0,0,0, 0,0,0,0};
    test_diff_m0("BLAKE  DIFF r=1", 1, 0, 0, bk_d1_in, bk_d1_out, N);

    uint32_t bk_d2_in[16] = {0x80000000,0,0,0x80000000, 0,0,0,0x80000000, 0x80000000,0,0,0x80000080, 0x80008000,0,0,0x00800000};
    uint32_t bk_d2_out[16]= {0x80000000,0,0,0, 0,0x00010000,0,0, 0,0,0x00800000,0, 0,0,0,0x00800000};
    test_diff_m0("BLAKE  DIFF r=2", 2, 0, 2, bk_d2_in, bk_d2_out, N);

    uint32_t bk_d3_in[16] = {0x00000800,0x80008000,0x80000000,0, 0x80000800,0x80008000,0,0,
                             0x80000000,0x80808080,0x80000000,0, 0x80000000,0x00800080,0x80008000,0};
    uint32_t bk_d3_out[16]= {0,0,0x80000008,0, 0,0,0x10110101,0, 0,0,0x08808080,0, 0,0,0x08800080,0};
    test_diff_m0("BLAKE  DIFF r=3", 3, 0, 12, bk_d3_in, bk_d3_out, N * 4);

    /* 3. ChaCha LIN r=1, 2, 3 */
    uint32_t cc_l1_in[16] = {0,0,0,0, 0,0,0,0, 0,0,0,0, 1,0,0,0};
    uint32_t cc_l1_out[16]= {0x00010001,0,0,0, 0x80,0,0,0, 1,0,0,0, 0x01000000,0,0,0};
    test_lin_m0("ChaCha LIN  r=1", 1, 1, 0, cc_l1_in, cc_l1_out, N);

    uint32_t cc_l2_in[16] = {0x00018000,0,0,0, 0x00010000,0,0,0, 1,0,0,0, 0x00010000,0,0,0};
    uint32_t cc_l2_out[16]= {0,0x00010001,1,0, 0,0,0x80,0, 1,0,0,1, 0x01000000,0x00000101,0,0};
    test_lin_m0("ChaCha LIN  r=2", 2, 1, 1, cc_l2_in, cc_l2_out, N);

    uint32_t cc_l3_in[16] = {0x19,0,0,0, 0x00100019,0,0,0, 0x00100000,0,0,0, 0x18,0,0,0};
    uint32_t cc_l3_out[16]= {1,0,0x1800,0x00010001, 0x00080080,0x04000040,0,0x80,
                             0x1000,0x80000080,0x1000,1, 1,0x000c00c0,0x00181800,0x01000000};
    test_lin_m0("ChaCha LIN  r=3", 3, 1, 6, cc_l3_in, cc_l3_out, N);

    /* 4. BLAKE(m=0) LIN r=1, 2, 3 */
    uint32_t bk_l1_in[16] = {0,0,0,0, 0,0,0,0, 0,0,0,0, 1,0,0,0};
    uint32_t bk_l1_out[16]= {0x00010001,0,0,0, 0x02000000,0,0,0, 1,0,0,0, 0x100,0,0,0};
    test_lin_m0("BLAKE  LIN  r=1", 1, 0, 0, bk_l1_in, bk_l1_out, N);

    uint32_t bk_l2_in[16] = {0x00018000,0,0,0, 0x00010000,0,0,0, 1,0,0,0, 0x00010000,0,0,0};
    uint32_t bk_l2_out[16]= {0,0x00010001,1,0, 0,0,0x02000000,0, 1,0,0,1, 0x100,0x01000001,0,0};
    test_lin_m0("BLAKE  LIN  r=2", 2, 0, 1, bk_l2_in, bk_l2_out, N);

    uint32_t bk_l3_in[16] = {0x10000001,0,0,0, 0x18001001,0,0,0, 0x1800,0,0,0, 0x10000000,0,0,0};
    uint32_t bk_l3_out[16]= {1,0,0x00180000,0x00010001, 0x02002000,0x04000040,0,0x02000000,
                             0x00100000,0x02000002,0x00100000,1, 1,0x03003000,0x00181800,0x100};
    test_lin_m0("BLAKE  LIN  r=3", 3, 0, 6, bk_l3_in, bk_l3_out, N);

    /* 5. f_B3 FREE-START R=2 (prob 2^-1!) and FIXED-STATE R=1 (prob 2^-1!) */
    uint32_t fb_f2_in[16] = {0x80000000,0,0,0, 0,0,0,0, 0x80000000,0,0,0, 0x80008000,0,0,0};
    uint32_t fb_f2_m[16]  = {0,0,0,0, 0,0,0,0, 0x80000000,0,0,0, 0,0,0,0};
    test_diff_fb3("fB3 FREE  R=2 (b=64)", 2, 1, fb_f2_in, fb_f2_m, N);

    uint32_t zero[16] = {0};
    uint32_t fb_x1_m[16]  = {0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0x80000000};
    test_diff_fb3("fB3 FIXED R=1 (b=64)", 1, 1, zero, fb_x1_m, N);
    return 0;
}
