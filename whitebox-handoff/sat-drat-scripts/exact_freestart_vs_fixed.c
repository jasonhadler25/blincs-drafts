#include <stdio.h>
#include <stdint.h>
#include <string.h>

static const int COLS[4][4]  = {{0,4,8,12}, {1,5,9,13}, {2,6,10,14}, {3,7,11,15}};
static const int DIAGS[4][4] = {{0,5,10,15}, {1,6,11,12}, {2,7,8,13}, {3,4,9,14}};
static const int PERM[16]    = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};
static uint16_t feas_mask[4][16];
static int sched[7][16];
static uint16_t t_pat[2][4][16];
static uint16_t t_other_bases[2][4][4096];
static uint8_t coll256[65536];

static inline int ok3(int x, int y, int z) { return (x + y + z) != 1; }
static inline int ok4(int w, int x, int y, int z) { return (w + x + y + z) != 1; }

int main(void) {
    for (int dmx = 0; dmx < 2; dmx++)
        for (int dmy = 0; dmy < 2; dmy++)
            for (int in_m = 0; in_m < 16; in_m++) {
                int a=(in_m>>0)&1, b=(in_m>>1)&1, c=(in_m>>2)&1, d=(in_m>>3)&1;
                uint16_t omask = 0;
                for (int out_m = 0; out_m < 16; out_m++) {
                    int a2=(out_m>>0)&1, b2=(out_m>>1)&1, c2=(out_m>>2)&1, d2=(out_m>>3)&1;
                    for (int mid = 0; mid < 16; mid++) {
                        int a1=(mid>>0)&1, b1=(mid>>1)&1, c1=(mid>>2)&1, d1=(mid>>3)&1;
                        if (ok4(a,b,dmx,a1) && ok3(d,a1,d1) && ok3(c,d1,c1) && ok3(b,c1,b1) &&
                            ok4(a1,b1,dmy,a2) && ok3(d1,a2,d2) && ok3(c1,d2,c2) && ok3(b1,c2,b2)) {
                            omask |= (1u << out_m); break;
                        }
                    }
                }
                feas_mask[dmx*2 + dmy][in_m] = omask;
            }
    int mw[16], tmp[16];
    for (int i = 0; i < 16; i++) mw[i] = i;
    for (int r = 0; r < 7; r++) {
        memcpy(sched[r], mw, sizeof(mw));
        for (int i = 0; i < 16; i++) tmp[i] = mw[PERM[i]];
        memcpy(mw, tmp, sizeof(mw));
    }
    for (int h = 0; h < 2; h++)
        for (int g = 0; g < 4; g++) {
            const int *tup = (h == 0) ? COLS[g] : DIAGS[g];
            for (int p = 0; p < 16; p++) {
                uint16_t v = 0;
                for (int k = 0; k < 4; k++) if ((p >> k) & 1) v |= (1u << tup[k]);
                t_pat[h][g][p] = v;
            }
            int obits[12], oc = 0;
            for (int i = 0; i < 16; i++)
                if (i!=tup[0] && i!=tup[1] && i!=tup[2] && i!=tup[3]) obits[oc++] = (1u << i);
            for (int idx = 0; idx < 4096; idx++) {
                uint16_t base = 0;
                for (int k = 0; k < 12; k++) if ((idx >> k) & 1) base |= obits[k];
                t_other_bases[h][g][idx] = base;
            }
        }
    for (int s = 0; s < 65536; s++) {
        int ok256 = 1;
        for (int i = 0; i < 8; i++) if (((s>>i)&1) != ((s>>(i+8))&1)) ok256 = 0;
        coll256[s] = ok256;
    }
    uint8_t dp[65536], ndp[65536];
    // Test free-start CV (init mask in 1..255 with mm=0, OR init mask in 0..255 with mm in 1-word diffs)
    int best_fs_256 = 200;
    uint32_t best_mm = 0;
    // mm = 0 (only Δh != 0, like 0x1 K_V with same root and different P*!)
    for (int test = 0; test <= 16; test++) {
        uint32_t mm = (test == 0) ? 0 : (1u << (test - 1));
        memset(dp, 200, sizeof(dp));
        for (int s = (mm == 0 ? 1 : 0); s < 256; s++) dp[s] = 0; // arbitrary Δh in v[0..7]!
        for (int r = 0; r < 7; r++)
            for (int h = 0; h < 2; h++) {
                int base_m = (h == 0) ? 0 : 8;
                for (int g = 0; g < 4; g++) {
                    int mcode = (((mm >> sched[r][base_m + 2*g]) & 1) << 1) | ((mm >> sched[r][base_m + 2*g + 1]) & 1);
                    const uint16_t *pat = t_pat[h][g];
                    const uint16_t *bases = t_other_bases[h][g];
                    const uint16_t *ftbl = feas_mask[mcode];
                    memset(ndp, 200, sizeof(ndp));
                    for (int bi = 0; bi < 4096; bi++) {
                        uint16_t base = bases[bi];
                        for (int in_m = 0; in_m < 16; in_m++) {
                            uint8_t c = dp[base | pat[in_m]];
                            if (c >= 200) continue;
                            uint8_t nc = c + ((in_m != 0 || mcode != 0) ? 1 : 0);
                            uint16_t om = ftbl[in_m];
                            while (om) {
                                int o = __builtin_ctz(om); om &= om - 1;
                                uint16_t dst = base | pat[o];
                                if (nc < ndp[dst]) ndp[dst] = nc;
                            }
                        }
                    }
                    memcpy(dp, ndp, sizeof(dp));
                }
            }
        int l256 = 200;
        for (int s = 0; s < 65536; s++) if (coll256[s] && dp[s] < l256) l256 = dp[s];
        if (l256 < best_fs_256) { best_fs_256 = l256; best_mm = mm; }
    }
    printf("Free-start CV (Δh in v[0..7] + 0/1-word Δm, 7 rds): min_256b_coll = %d active G-calls (mm=0x%04x) vs FIXED-CV min = 22..23!\n",
           best_fs_256, best_mm);
    return 0;
}
