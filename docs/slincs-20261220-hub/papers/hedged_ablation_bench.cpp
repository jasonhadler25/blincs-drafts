// Hedged-2-NMAC vs Hedged-1-NMAC vs Hedged-1-NMAC+Mix64* vs Native BLAKE3 keyed_hash
// Part A: Live reduced-round BLAKE3 DL sweep (N = 2^20 pairs) isolating EXACTLY what each layer buys:
//   1. Native keyed_hash(sk, M)               [1r total]  (flip M[15] MSB)
//   2. Hedged-1-NMAC raw (D || opt_rand)      [2r total]  (flip opt_rand[7] MSB at fixed D; flip M[15] MSB stuck RNG)
//   3. Hedged-1-NMAC + Mix64*(D || opt_rand)  [2r total]  (flip opt_rand[7] MSB at fixed D; flip M[15] MSB stuck RNG)
//   4. Hedged-2-NMAC (Double outer, 4 calls)  [3r total]  (flip opt_rand[7] MSB at fixed D; flip M[15] MSB stuck RNG)
// Part B: Concrete single-thread scalar BLAKE3 latency/overhead on Apple M6 at 64 B, 1 KiB, 64 KiB, 1 MiB
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cmath>
#include <chrono>
#include <vector>
#include <thread>

static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }
static const uint32_t IV[8] = {
    0x6A09E667u,0xBB67AE85u,0x3C6EF372u,0xA54FF53Au,
    0x510E527Fu,0x9B05688Cu,0x1F83D9ABu,0x5BE0CD19u
};
static const uint8_t PERM[16] = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};

static inline void g3(uint32_t s[16], int a,int b,int c,int d, uint32_t mx, uint32_t my) {
    s[a]+=s[b]+mx; s[d]=rotr32(s[d]^s[a],16); s[c]+=s[d]; s[b]=rotr32(s[b]^s[c],12);
    s[a]+=s[b]+my; s[d]=rotr32(s[d]^s[a],8);  s[c]+=s[d]; s[b]=rotr32(s[b]^s[c],7);
}
static void b3_hr(const uint32_t cv[8], const uint32_t m_in[16], uint64_t ctr, uint32_t blen, uint32_t flg, int hr_max, uint32_t out[8]) {
    uint32_t s[16], m[16];
    memcpy(s, cv, 32); memcpy(s+8, IV, 16);
    s[12]=(uint32_t)ctr; s[13]=(uint32_t)(ctr>>32); s[14]=blen; s[15]=flg;
    memcpy(m, m_in, 64);
    for (int hr = 0; hr < hr_max; hr++) {
        if ((hr & 1) == 0) {
            g3(s,0,4,8,12,m[0],m[1]); g3(s,1,5,9,13,m[2],m[3]);
            g3(s,2,6,10,14,m[4],m[5]); g3(s,3,7,11,15,m[6],m[7]);
        } else {
            g3(s,0,5,10,15,m[8],m[9]); g3(s,1,6,11,12,m[10],m[11]);
            g3(s,2,7,8,13,m[12],m[13]); g3(s,3,4,9,14,m[14],m[15]);
            uint32_t nm[16]; for (int i=0;i<16;i++) nm[i]=m[PERM[i]]; memcpy(m,nm,64);
        }
    }
    for (int i=0;i<8;i++) out[i]=s[i]^s[i+8];
}

static inline void rotl128_b(const uint8_t in[16], uint8_t out[16], int r) {
    for (int i = 0; i < 16; i++) out[i] = in[(i - r + 16) & 15];
}
static void mix64_star(const uint32_t in_w[16], uint32_t out_w[16]) {
    uint8_t c[64], a[64], t1[16],t2[16],t3[16],t4[16],t5[16],t6[16];
    memcpy(c, in_w, 64);
    uint8_t *c0=c,*c1=c+16,*c2=c+32,*c3=c+48;
    uint8_t *a0=a,*a1=a+16,*a2=a+32,*a3=a+48;
    rotl128_b(c1,t1,4); rotl128_b(c1,t2,1);
    for (int i=0;i<16;i++) a2[i]=c2[i]^c0[i]^t1[i]^t2[i];
    rotl128_b(c0,t1,8);
    for (int i=0;i<16;i++) a3[i]=c3[i]^t1[i]^c1[i];
    rotl128_b(a2,t1,6); rotl128_b(a2,t2,13); rotl128_b(a2,t3,15);
    rotl128_b(a3,t4,7); rotl128_b(a3,t5,11); rotl128_b(a3,t6,15);
    for (int i=0;i<16;i++) a0[i]=c0[i]^t1[i]^t2[i]^t3[i]^t4[i]^t5[i]^t6[i];
    rotl128_b(a2,t1,4); rotl128_b(a2,t2,12);
    rotl128_b(a3,t3,1); rotl128_b(a3,t4,5); rotl128_b(a3,t5,10);
    for (int i=0;i<16;i++) a1[i]=c1[i]^t1[i]^t2[i]^t3[i]^t4[i]^t5[i];
    memcpy(out_w, a, 64);
}

struct SM64 {
    uint64_t x;
    uint64_t next() {
        uint64_t z=(x+=0x9e3779b97f4a7c15ULL);
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL; z=(z^(z>>27))*0x94d049bb133111ebULL; return z^(z>>31);
    }
};

// Modes:
//  0: Native keyed_hash(sk, M), vary M[15] MSB
//  1: Hedged-1-NMAC raw outer (D || r), FIXED D, vary r[7] MSB  (tests broken-keyed_hash + R0_Diag bypass!)
//  2: Hedged-1-NMAC + Mix64*(D || r),   FIXED D, vary r[7] MSB  (tests 3-call Mix64* fix!)
//  3: Hedged-2-NMAC Double(sk, D, r),   FIXED D, vary r[7] MSB  (tests 4-call Double!)
//  4: Hedged-1-NMAC raw (stuck r=0),    vary M[15] MSB          (2r total: keyed_hash + 1 outer)
//  5: Hedged-2-NMAC Double (stuck r=0), vary M[15] MSB          (3r total: keyed_hash + 2 outer)
static double dl_sweep(const char* label, int mode, int hr, uint64_t N) {
    int nthr = 8;
    uint64_t per = N / nthr;
    std::vector<std::vector<uint64_t>> cnt(nthr, std::vector<uint64_t>(256, 0));
    std::vector<std::thread> ths;
    for (int t = 0; t < nthr; t++) {
        ths.emplace_back([&, t]() {
            SM64 rng{0x202612210000ULL ^ (uint64_t)(t+1)*0x9e3779b97f4a7c15ULL ^ (uint64_t)mode*97 ^ (uint64_t)hr*13};
            uint32_t sk[8], Kin[8], z16[16]={0};
            for (int i=0;i<8;i++) sk[i]=(uint32_t)rng.next();
            b3_hr(sk, z16, (1ULL<<54), 64, 0x1B, hr, Kin);
            uint32_t M[16], M2[16], blk1[16], blk2[16], mblk1[16], mblk2[16], o1[8], o2[8];
            for (uint64_t p = 0; p < per; p++) {
                for (int i=0;i<16;i++) M[i]=(uint32_t)rng.next();
                memcpy(M2, M, 64);
                M2[15] ^= 0x80000000u;
                if (mode == 0) {
                    b3_hr(sk, M,  0, 64, 0x1B, hr, o1);
                    b3_hr(sk, M2, 0, 64, 0x1B, hr, o2);
                } else if (mode == 1) {
                    // D = M[0..7], r = M[8..15], r2 flips r[7] MSB
                    b3_hr(sk, M,  (2ULL<<54), 64, 0x1B, hr, o1);
                    b3_hr(sk, M2, (2ULL<<54), 64, 0x1B, hr, o2);
                } else if (mode == 2) {
                    mix64_star(M, mblk1); mix64_star(M2, mblk2);
                    b3_hr(sk, mblk1, (2ULL<<54), 64, 0x1B, hr, o1);
                    b3_hr(sk, mblk2, (2ULL<<54), 64, 0x1B, hr, o2);
                } else if (mode == 3) {
                    uint32_t y1[8], y2[8];
                    b3_hr(sk, M,  (2ULL<<54), 64, 0x1B, hr, y1);
                    for (int i=0;i<8;i++) { blk1[i]=M[8+i]^y1[i]; blk1[8+i]=M[i]; }
                    b3_hr(sk, blk1, (2ULL<<54)|(1ULL<<53), 64, 0x1B, hr, o1);
                    for (int i=0;i<8;i++) o1[i]^=y1[i];

                    b3_hr(sk, M2, (2ULL<<54), 64, 0x1B, hr, y2);
                    for (int i=0;i<8;i++) { blk2[i]=M2[8+i]^y2[i]; blk2[8+i]=M2[i]; }
                    b3_hr(sk, blk2, (2ULL<<54)|(1ULL<<53), 64, 0x1B, hr, o2);
                    for (int i=0;i<8;i++) o2[i]^=y2[i];
                } else if (mode == 4) {
                    uint32_t D1[8], D2[8];
                    b3_hr(Kin, M,  0, 64, 0x1B, hr, D1);
                    b3_hr(Kin, M2, 0, 64, 0x1B, hr, D2);
                    memset(blk1,0,64); memset(blk2,0,64);
                    memcpy(blk1, D1, 32); memcpy(blk2, D2, 32);
                    b3_hr(sk, blk1, (2ULL<<54), 32, 0x1B, hr, o1);
                    b3_hr(sk, blk2, (2ULL<<54), 32, 0x1B, hr, o2);
                } else {
                    uint32_t D1[8], D2[8], y1[8], y2[8];
                    b3_hr(Kin, M,  0, 64, 0x1B, hr, D1);
                    b3_hr(Kin, M2, 0, 64, 0x1B, hr, D2);
                    memset(blk1,0,64); memcpy(blk1,D1,32);
                    b3_hr(sk, blk1, (2ULL<<54), 32, 0x1B, hr, y1);
                    memcpy(blk1,y1,32); memcpy(blk1+8,D1,32);
                    b3_hr(sk, blk1, (2ULL<<54)|(1ULL<<53), 64, 0x1B, hr, o1);
                    for (int i=0;i<8;i++) o1[i]^=y1[i];

                    memset(blk2,0,64); memcpy(blk2,D2,32);
                    b3_hr(sk, blk2, (2ULL<<54), 32, 0x1B, hr, y2);
                    memcpy(blk2,y2,32); memcpy(blk2+8,D2,32);
                    b3_hr(sk, blk2, (2ULL<<54)|(1ULL<<53), 64, 0x1B, hr, o2);
                    for (int i=0;i<8;i++) o2[i]^=y2[i];
                }
                for (int w=0;w<8;w++) { uint32_t d=o1[w]^o2[w]; for (int b=0;b<32;b++) cnt[t][32*w+b]+=(d>>b)&1; }
            }
        });
    }
    for (auto& th : ths) th.join();
    double mz = 0; int mb = -1;
    for (int b=0;b<256;b++) {
        uint64_t s=0; for (int t=0;t<nthr;t++) s+=cnt[t][b];
        double z = fabs((double)s - 0.5*N)/(0.5*sqrt((double)N));
        if (z > mz) { mz = z; mb = b; }
    }
    printf("  %-48s | hr=%d (%.1fr/call) | max_z = %8.2f sigma (bit %3d)\n", label, hr, hr*0.5, mz, mb);
    return mz;
}

// Single-thread scalar BLAKE3 full-7r timing benchmark
static uint32_t sink = 0;
static double bench_ns(int extra_calls, int msg_blocks, int iters, bool use_mix) {
    uint32_t cv[8], m[16]={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16}, out[8], tmp[16];
    memcpy(cv, IV, 32);
    auto t0 = std::chrono::steady_clock::now();
    for (int it = 0; it < iters; it++) {
        m[0] ^= (uint32_t)it;
        for (int b = 0; b < msg_blocks; b++) { b3_hr(cv, m, b, 64, 0x1B, 14, out); cv[0] ^= out[0]; }
        if (use_mix) { mix64_star(m, tmp); b3_hr(cv, tmp, 0, 64, 0x1B, 14, out); }
        for (int e = (use_mix ? 1 : 0); e < extra_calls; e++) { b3_hr(cv, m, e, 64, 0x1B, 14, out); cv[1] ^= out[1]; }
        sink ^= out[0];
    }
    auto t1 = std::chrono::steady_clock::now();
    return std::chrono::duration<double, std::nano>(t1 - t0).count() / iters;
}

int main() {
    uint64_t N = 1ULL << 20;
    printf("=== PART A: LIVE REDUCED-ROUND BLAKE3 ABLATION (N = 2^20 pairs) ===\n");
    for (int hr : {2, 3, 4}) {
        dl_sweep("0. Native keyed_hash(sk, M) [1 call, M[15]]",     0, hr, N);
        dl_sweep("1. Hedged-1-NMAC raw (D||r) [3 calls, fixed D]",   1, hr, N);
        dl_sweep("2. Hedged-1-NMAC+Mix64* [3 calls, fixed D]",       2, hr, N);
        dl_sweep("3. Hedged-2-NMAC Double [4 calls, fixed D]",       3, hr, N);
        dl_sweep("4. Hedged-1-NMAC raw [3 calls, stuck r=0, M[15]]", 4, hr, N);
        dl_sweep("5. Hedged-2-NMAC Double [4c, stuck r=0, M[15]]",   5, hr, N);
        printf("\n");
    }
    printf("=== PART B: APPLE M6 SINGLE-THREAD SCALAR BLAKE3-7r LATENCY ===\n");
    for (int mb : {1, 16, 1024}) { // 64 B, 1 KiB, 64 KiB
        int iters = (mb == 1) ? 200000 : (mb == 16 ? 20000 : 1000);
        double t_nat = bench_ns(0, mb, iters, false);
        double t_h1  = bench_ns(2, mb, iters, false);
        double t_h1m = bench_ns(2, mb, iters, true);
        double t_h2  = bench_ns(3, mb, iters, false);
        printf("  msg=%5d B (%4d blks): Native=%7.1f ns | Hedged-1=%7.1f ns (%.2fx) | H1+Mix64*=%7.1f ns (%.2fx) | Hedged-2=%7.1f ns (%.2fx)\n",
               mb*64, mb, t_nat, t_h1, t_h1/t_nat, t_h1m, t_h1m/t_nat, t_h2, t_h2/t_nat);
    }
    return sink == 0x12345678u;
}
