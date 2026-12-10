#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static uint64_t rng_s[2] = {0x9e3779b97f4a7c15ULL, 0xbf58476d1ce4e5b9ULL};
static inline uint64_t xorshift128p(void) {
    uint64_t x = rng_s[0], y = rng_s[1];
    rng_s[0] = y; x ^= x << 23; rng_s[1] = x ^ y ^ (x >> 17) ^ (y >> 26);
    return rng_s[1] + y;
}
static inline uint32_t rotl32(uint32_t x, int r) { return (x << r) | (x >> (32 - r)); }
static inline uint32_t rotr32(uint32_t x, int r) { return (x >> r) | (x << (32 - r)); }

static void qr_cc(uint32_t v[16], int a, int b, int c, int d) {
    v[a]+=v[b]; v[d]=rotl32(v[d]^v[a],16); v[c]+=v[d]; v[b]=rotl32(v[b]^v[c],12);
    v[a]+=v[b]; v[d]=rotl32(v[d]^v[a], 8); v[c]+=v[d]; v[b]=rotl32(v[b]^v[c], 7);
}
static void qr_b3(uint32_t v[16], int a, int b, int c, int d, uint32_t mx, uint32_t my) {
    v[a]+=v[b]+mx; v[d]=rotr32(v[d]^v[a],16); v[c]+=v[d]; v[b]=rotr32(v[b]^v[c],12);
    v[a]+=v[b]+my; v[d]=rotr32(v[d]^v[a], 8); v[c]+=v[d]; v[b]=rotr32(v[b]^v[c], 7);
}
static void test_1sr(const char *name, int is_blake, const uint32_t din[16], const uint32_t dout[16], int w) {
    uint64_t N = 1ULL << 20, hits = 0;
    for (uint64_t t = 0; t < N; t++) {
        uint32_t v1[16], v2[16];
        for (int i = 0; i < 16; i += 2) {
            uint64_t r = xorshift128p();
            v1[i] = (uint32_t)r; v1[i+1] = (uint32_t)(r >> 32);
            v2[i] = v1[i] ^ din[i]; v2[i+1] = v1[i+1] ^ din[i+1];
        }
        int q[4][4] = {{0,4,8,12},{1,5,9,13},{2,6,10,14},{3,7,11,15}};
        for (int i = 0; i < 4; i++) {
            if (is_blake) { qr_b3(v1,q[i][0],q[i][1],q[i][2],q[i][3],0,0); qr_b3(v2,q[i][0],q[i][1],q[i][2],q[i][3],0,0); }
            else { qr_cc(v1,q[i][0],q[i][1],q[i][2],q[i][3]); qr_cc(v2,q[i][0],q[i][1],q[i][2],q[i][3]); }
        }
        int ok = 1;
        for (int i = 0; i < 16; i++) if ((v1[i] ^ v2[i]) != dout[i]) { ok = 0; break; }
        hits += ok;
    }
    double emp = (double)hits / (double)N;
    printf("%-28s pred=2^-%2d  hits=%7llu/%llu  emp=2^%.2f  ratio=%.2f\n",
           name, w, (unsigned long long)hits, (unsigned long long)N, -log2(emp), emp * (double)(1ULL << w));
}

int main(void) {
    uint32_t din_T[16] = {0}; din_T[12] = 0x00008000;
    uint32_t dout_bT[16] = {0}; dout_bT[0]=0x00080000; dout_bT[4]=0x01011010; dout_bT[8]=0x80800800; dout_bT[12]=0x00800800;
    uint32_t dout_cT[16] = {0}; dout_cT[0]=0x00000800; dout_cT[4]=0x04044040; dout_cT[8]=0x80080080; dout_cT[12]=0x00080080;
    uint32_t din_K[16] = {0}; din_K[8] = 0x80000000;
    uint32_t dout_bK[16] = {0}; dout_bK[0]=0x00080000; dout_bK[4]=0x01001010; dout_bK[8]=0x80000800; dout_bK[12]=0x00000800;

    test_1sr("BLAKE(m=0) DIFF T r=1",  1, din_T, dout_bT, 3);
    test_1sr("ChaCha     DIFF T r=1",  0, din_T, dout_cT, 3);
    test_1sr("BLAKE(m=0) DIFF K r=1",  1, din_K, dout_bK, 2);

    // Check f_B3 fixed b=16 HR0 (m[3] = 0x80000000 -> weight 1, prob 2^-1!)
    // and fixed b=4 HR0 (m[0] = 0x80088000 -> weight 10!)
    uint64_t N = 1ULL << 20;
    // Exact HR0 output for m[3] = 0x80000000:
    // a1=a+b (da1=0), d1=0, c1=0, b1=0; a2=a1+b1+0x80000000 (da2=0x80000000 w=0);
    // d2=rotr(0x80000000, 8)=0x00800000; c2=c1+d2 (dc2=0x00800000 w=1);
    // b2=rotr(0x00800000, 7)=0x00010000!
    uint64_t h16 = 0;
    for (uint64_t t = 0; t < N; t++) {
        uint32_t v1[16], v2[16];
        for (int i = 0; i < 16; i += 2) { uint64_t r = xorshift128p(); v1[i]=v2[i]=(uint32_t)r; v1[i+1]=v2[i+1]=(uint32_t)(r>>32); }
        uint32_t m1 = (uint32_t)xorshift128p(), m2 = m1 ^ 0x80000000u;
        qr_b3(v1, 1, 5, 9, 13, 0, m1); qr_b3(v2, 1, 5, 9, 13, 0, m2);
        if ((v1[1]^v2[1])==0x80000000u && (v1[5]^v2[5])==0x00010000u && (v1[9]^v2[9])==0x00800000u && (v1[13]^v2[13])==0x00800000u) h16++;
    }
    double e16 = (double)h16 / (double)N;
    printf("%-28s pred=2^- 1  hits=%7llu/%llu  emp=2^%.2f  ratio=%.2f\n",
           "f_B3 fixed b=16 HR0 (m[3])", (unsigned long long)h16, (unsigned long long)N, -log2(e16), e16 * 2.0);
    return 0;
}
