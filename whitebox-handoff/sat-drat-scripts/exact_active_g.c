#include <stdio.h>
#include <stdint.h>
#include <string.h>

static const int COLS[4][4]  = {{0,4,8,12}, {1,5,9,13}, {2,6,10,14}, {3,7,11,15}};
static const int DIAGS[4][4] = {{0,5,10,15}, {1,6,11,12}, {2,7,8,13}, {3,4,9,14}};
static const int PERM[16]    = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};

static uint16_t feas_mask[4][16]; // [dmx*2+dmy][in_m] -> 16-bit bitmask of feasible out_m
static int sched[7][16];
static uint16_t t_pat[2][4][16];
static uint16_t t_other_bases[2][4][4096];

static inline int ok3(int x, int y, int z) { return (x + y + z) != 1; }
static inline int ok4(int w, int x, int y, int z) { return (w + x + y + z) != 1; }

static void init_tables(void) {
    for (int dmx = 0; dmx < 2; dmx++) {
        for (int dmy = 0; dmy < 2; dmy++) {
            for (int in_m = 0; in_m < 16; in_m++) {
                int a=(in_m>>0)&1, b=(in_m>>1)&1, c=(in_m>>2)&1, d=(in_m>>3)&1;
                uint16_t omask = 0;
                for (int out_m = 0; out_m < 16; out_m++) {
                    int a2=(out_m>>0)&1, b2=(out_m>>1)&1, c2=(out_m>>2)&1, d2=(out_m>>3)&1;
                    int ok = 0;
                    for (int mid = 0; mid < 16; mid++) {
                        int a1=(mid>>0)&1, b1=(mid>>1)&1, c1=(mid>>2)&1, d1=(mid>>3)&1;
                        if (ok4(a,b,dmx,a1) && ok3(d,a1,d1) && ok3(c,d1,c1) && ok3(b,c1,b1) &&
                            ok4(a1,b1,dmy,a2) && ok3(d1,a2,d2) && ok3(c1,d2,c2) && ok3(b1,c2,b2)) {
                            ok = 1; break;
                        }
                    }
                    if (ok) omask |= (1u << out_m);
                }
                feas_mask[dmx*2 + dmy][in_m] = omask;
            }
        }
    }
    int mw[16], tmp[16];
    for (int i = 0; i < 16; i++) mw[i] = i;
    for (int r = 0; r < 7; r++) {
        memcpy(sched[r], mw, sizeof(mw));
        for (int i = 0; i < 16; i++) tmp[i] = mw[PERM[i]];
        memcpy(mw, tmp, sizeof(mw));
    }
    for (int h = 0; h < 2; h++) {
        for (int g = 0; g < 4; g++) {
            const int *tup = (h == 0) ? COLS[g] : DIAGS[g];
            for (int p = 0; p < 16; p++) {
                uint16_t v = 0;
                for (int k = 0; k < 4; k++) if ((p >> k) & 1) v |= (1u << tup[k]);
                t_pat[h][g][p] = v;
            }
            int obits[12], oc = 0;
            for (int i = 0; i < 16; i++) {
                if (i!=tup[0] && i!=tup[1] && i!=tup[2] && i!=tup[3]) obits[oc++] = (1u << i);
            }
            for (int idx = 0; idx < 4096; idx++) {
                uint16_t base = 0;
                for (int k = 0; k < 12; k++) if ((idx >> k) & 1) base |= obits[k];
                t_other_bases[h][g][idx] = base;
            }
        }
    }
}

static uint8_t dp[65536], ndp[65536];
static uint8_t coll128[65536], coll256[65536];

static void solve_msg_mask(uint32_t msg_mask, int n_rounds, int *out_any, int *out_128, int *out_256) {
    memset(dp, 200, sizeof(dp));
    dp[0] = 0; // FIXED initial state v[0..15]!
    for (int r = 0; r < n_rounds; r++) {
        for (int h = 0; h < 2; h++) {
            int base_m = (h == 0) ? 0 : 8;
            for (int g = 0; g < 4; g++) {
                int dmx = (msg_mask >> sched[r][base_m + 2*g]) & 1;
                int dmy = (msg_mask >> sched[r][base_m + 2*g + 1]) & 1;
                int mcode = dmx*2 + dmy;
                const uint16_t *pat = t_pat[h][g];
                const uint16_t *bases = t_other_bases[h][g];
                const uint16_t *ftbl = feas_mask[mcode];
                memset(ndp, 200, sizeof(ndp));
                for (int bi = 0; bi < 4096; bi++) {
                    uint16_t base = bases[bi];
                    // in_m = 0..15
                    for (int in_m = 0; in_m < 16; in_m++) {
                        uint8_t c = dp[base | pat[in_m]];
                        if (c >= 200) continue;
                        uint8_t nc = c + ((in_m != 0 || mcode != 0) ? 1 : 0);
                        uint16_t om = ftbl[in_m];
                        while (om) {
                            int o = __builtin_ctz(om);
                            om &= om - 1;
                            uint16_t dst = base | pat[o];
                            if (nc < ndp[dst]) ndp[dst] = nc;
                        }
                    }
                }
                memcpy(dp, ndp, sizeof(dp));
            }
        }
    }
    int ma = 200, m128 = 200, m256 = 200;
    for (int s = 0; s < 65536; s++) {
        uint8_t c = dp[s];
        if (c < ma) ma = c;
        if (coll128[s] && c < m128) m128 = c;
        if (coll256[s] && c < m256) m256 = c;
    }
    *out_any = ma; *out_128 = m128; *out_256 = m256;
}

int main(void) {
    init_tables();
    for (int s = 0; s < 65536; s++) {
        int ok128 = 1, ok256 = 1;
        for (int i = 0; i < 4; i++) if (((s>>i)&1) != ((s>>(i+8))&1)) ok128 = 0;
        for (int i = 0; i < 8; i++) if (((s>>i)&1) != ((s>>(i+8))&1)) ok256 = 0;
        coll128[s] = ok128; coll256[s] = ok256;
    }
    // Check b=16 (4 words: 15 masks), b=20 (5 words: 31 masks), b=32 (8 words: 255 masks), b=40 (10 words: 1023 masks)!
    int widths[] = {4, 5, 8, 10};
    const char *labels[] = {"b=16 (0x5,0x9: m[0..3])", "b=20 (0xC: m[0..4])", "b=32 (0x6,0xB: m[0..7])", "b=40 (0x1: m[0..9])"};
    for (int wi = 0; wi < 4; wi++) {
        int nw = widths[wi];
        int ba=200, b128=200, b256=200, m128=0, m256=0;
        for (uint32_t mm = 1; mm < (1u << nw); mm++) {
            int a, c128, c256;
            solve_msg_mask(mm, 7, &a, &c128, &c256);
            if (a < ba) ba = a;
            if (c128 < b128) { b128 = c128; m128 = mm; }
            if (c256 < b256) { b256 = c256; m256 = mm; }
        }
        printf("%-26s (ALL %4u masks, 7 rds): min_any=%2d, min_128b_coll=%2d (mask=0x%03x), min_256b_coll=%2d (mask=0x%03x)\n",
               labels[wi], (1u<<nw)-1, ba, b128, m128, b256, m256);
    }
    // Also check round-by-round 1..7 for b=16 (all 15 masks) and b=32 (all 255 masks)!
    printf("\nRound-by-round (1..7 full rounds) exact min active G-calls for 128-bit collision (fixed v[0..15]):\n");
    for (int wi = 0; wi < 3; wi++) {
        int nw = widths[wi];
        printf("  %-26s:", labels[wi]);
        for (int r = 1; r <= 7; r++) {
            int b128 = 200;
            for (uint32_t mm = 1; mm < (1u << nw); mm++) {
                int a, c128, c256;
                solve_msg_mask(mm, r, &a, &c128, &c256);
                if (c128 < b128) b128 = c128;
            }
            printf(" R%d=%2d", r, b128);
        }
        printf("\n");
    }
    // Check ALL 1-word and 2-word masks for b=64 (16 + 120 = 136 masks)!
    int ba=200, b128=200, b256=200, m256=0;
    for (int i = 0; i < 16; i++) {
        int a, c128, c256;
        solve_msg_mask(1u<<i, 7, &a, &c128, &c256);
        if (a < ba) ba = a;
        if (c128 < b128) b128 = c128;
        if (c256 < b256) { b256 = c256; m256 = 1u<<i; }
        for (int j = i+1; j < 16; j++) {
            solve_msg_mask((1u<<i)|(1u<<j), 7, &a, &c128, &c256);
            if (a < ba) ba = a;
            if (c128 < b128) b128 = c128;
            if (c256 < b256) { b256 = c256; m256 = (1u<<i)|(1u<<j); }
        }
    }
    printf("\nb=64 (1- & 2-word diffs, 136 masks, 7 rds): min_any=%2d, min_128b_coll=%2d, min_256b_coll=%2d (mask=0x%04x)\n",
           ba, b128, b256, m256);
    return 0;
}
