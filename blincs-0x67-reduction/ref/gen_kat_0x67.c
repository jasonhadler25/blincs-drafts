/*
 * Standalone C11 reference implementation and KAT generator for locked BLINCS := SLINCS-128[BLAKE3]:
 *   PID = 0x67, N = 128 (n = 16 B), w = 4 (L = 64 + 4 = 68), layers = [7, 7, 8, 12] (H = 34, d = 4),
 *   FORS = 15 x 2^10, binary C_2 everywhere, wave-major + interleaved wots[l]||ht_auth[l] 7,632 B sig
 *   (ckpts[0..3]), 64 B independent keypair seed (sk_seed || pk_seed), 64 B VK = P || root32,
 *   dedicated 0xC HT_ROOT, derived SK_prf (0x0), 3-call disjoint H_msg (0x3/0x2),
 *   data || addr_8 (little-endian), standard unmodified BLAKE3 keyed_hash (t = 0).
 *
 * Build & run:
 *   cc -std=c11 -O3 -Wall -Wextra -Werror gen_kat_0x67.c -o gen_kat_0x67 && ./gen_kat_0x67 > blincs_0x67_kat.json
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PID_128F    0x67u
#define N_BYTES     16u
#define VK_LEN      64u
#define SIG_LEN     7632u
#define FORS_K      15u
#define FORS_A      10u
#define FORS_T      (1u << FORS_A)
#define H_L0        7u
#define H_L1        7u
#define H_L2        8u
#define H_L3        12u
#define H_TOTAL     34u
#define D_LAYERS    4u
#define WOTS_W      4u
#define WOTS_L1     64u
#define WOTS_L2     4u
#define WOTS_L      68u

/* ---- Unmodified standard BLAKE3 (keyed_hash, arbitrary length, t = 0) ---- */
static const uint32_t B3_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};
static const uint8_t B3_PERM[16] = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};
enum { F_CHUNK_START = 1u, F_CHUNK_END = 2u, F_PARENT = 4u, F_ROOT = 8u, F_KEYED_HASH = 16u };

static inline uint32_t rotr32(uint32_t x, unsigned n) { return (x >> n) | (x << (32u - n)); }
static inline uint32_t load32le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline void store32le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}
static inline void store64le(uint8_t *p, uint64_t v) {
    store32le(p, (uint32_t)v); store32le(p + 4, (uint32_t)(v >> 32));
}

static inline void g_round(uint32_t s[16], size_t a, size_t b, size_t c, size_t d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx; s[d] = rotr32(s[d] ^ s[a], 16);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 12);
    s[a] = s[a] + s[b] + my; s[d] = rotr32(s[d] ^ s[a], 8);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 7);
}

static void b3_compress(const uint32_t cv[8], const uint32_t m_in[16], uint64_t counter,
                        uint32_t block_len, uint32_t flags, uint32_t out8[8]) {
    uint32_t s[16], m[16], tmp[16];
    for (size_t i = 0; i < 8; i++) s[i] = cv[i];
    s[8] = B3_IV[0]; s[9] = B3_IV[1]; s[10] = B3_IV[2]; s[11] = B3_IV[3];
    s[12] = (uint32_t)counter; s[13] = (uint32_t)(counter >> 32);
    s[14] = block_len; s[15] = flags;
    memcpy(m, m_in, sizeof(m));
    for (int r = 0; r < 7; r++) {
        g_round(s, 0, 4,  8, 12, m[0],  m[1]);  g_round(s, 1, 5,  9, 13, m[2],  m[3]);
        g_round(s, 2, 6, 10, 14, m[4],  m[5]);  g_round(s, 3, 7, 11, 15, m[6],  m[7]);
        g_round(s, 0, 5, 10, 15, m[8],  m[9]);  g_round(s, 1, 6, 11, 12, m[10], m[11]);
        g_round(s, 2, 7,  8, 13, m[12], m[13]); g_round(s, 3, 4,  9, 14, m[14], m[15]);
        if (r < 6) {
            for (size_t i = 0; i < 16; i++) tmp[i] = m[B3_PERM[i]];
            memcpy(m, tmp, sizeof(m));
        }
    }
    for (size_t i = 0; i < 8; i++) out8[i] = s[i] ^ s[i + 8];
}

static void bytes_to_words8(const uint8_t in[32], uint32_t out[8]) {
    for (size_t i = 0; i < 8; i++) out[i] = load32le(in + 4 * i);
}
static void words8_to_bytes(const uint32_t in[8], uint8_t *out, size_t len) {
    uint8_t buf[32];
    for (size_t i = 0; i < 8; i++) store32le(buf + 4 * i, in[i]);
    memcpy(out, buf, len);
}

static void b3_keyed_1blk(const uint32_t kw[8], const uint8_t *in, size_t len, uint8_t *out, size_t out_len) {
    uint8_t blk[64];
    uint32_t mw[16], ow[8];
    memset(blk, 0, sizeof(blk));
    if (len) memcpy(blk, in, len);
    for (size_t i = 0; i < 16; i++) mw[i] = load32le(blk + 4 * i);
    b3_compress(kw, mw, 0, (uint32_t)len, F_KEYED_HASH | F_CHUNK_START | F_CHUNK_END | F_ROOT, ow);
    words8_to_bytes(ow, out, out_len);
}

static void b3_keyed_hash(const uint8_t key[32], const uint8_t *msg, size_t msg_len, uint8_t out[32]) {
    uint32_t kw[8];
    bytes_to_words8(key, kw);
    if (msg_len <= 64) { b3_keyed_1blk(kw, msg, msg_len, out, 32); return; }
    uint32_t stack[54][8];
    size_t sp = 0;
    uint64_t chunk_idx = 0;
    size_t pos = 0;
    while (pos < msg_len) {
        size_t chunk_len = msg_len - pos;
        if (chunk_len > 1024) chunk_len = 1024;
        uint32_t cv[8];
        memcpy(cv, kw, sizeof(cv));
        size_t cpos = 0;
        while (cpos < chunk_len) {
            size_t take = chunk_len - cpos;
            if (take > 64) take = 64;
            uint8_t blk[64];
            uint32_t mw[16];
            memset(blk, 0, sizeof(blk));
            memcpy(blk, msg + pos + cpos, take);
            for (size_t i = 0; i < 16; i++) mw[i] = load32le(blk + 4 * i);
            uint32_t fl = F_KEYED_HASH;
            if (cpos == 0) fl |= F_CHUNK_START;
            if (cpos + take == chunk_len) {
                fl |= F_CHUNK_END;
                if (chunk_idx == 0 && pos + chunk_len == msg_len) fl |= F_ROOT;
            }
            b3_compress(cv, mw, chunk_idx, (uint32_t)take, fl, cv);
            cpos += take;
        }
        pos += chunk_len;
        if (pos == msg_len && sp == 0) { words8_to_bytes(cv, out, 32); return; }
        uint64_t total_chunks = chunk_idx + 1;
        while ((total_chunks & 1u) == 0 && pos < msg_len) {
            uint32_t mw[16];
            memcpy(mw, stack[sp - 1], 8 * sizeof(uint32_t));
            memcpy(mw + 8, cv, 8 * sizeof(uint32_t));
            b3_compress(kw, mw, 0, 64, F_KEYED_HASH | F_PARENT, cv);
            sp--;
            total_chunks >>= 1;
        }
        if (pos < msg_len) {
            memcpy(stack[sp++], cv, sizeof(cv));
            chunk_idx++;
        } else {
            while (sp > 0) {
                uint32_t mw[16];
                memcpy(mw, stack[sp - 1], 8 * sizeof(uint32_t));
                memcpy(mw + 8, cv, 8 * sizeof(uint32_t));
                uint32_t fl = F_KEYED_HASH | F_PARENT | (sp == 1 ? F_ROOT : 0u);
                b3_compress(kw, mw, 0, 64, fl, cv);
                sp--;
            }
            words8_to_bytes(cv, out, 32);
            return;
        }
    }
}

/* ---- Frozen 64-bit addr_8 packers ---- */
static inline uint64_t pack_simple(uint8_t pid, uint8_t dom, uint32_t sub) {
    return ((uint64_t)pid << 56) | ((uint64_t)dom << 52) | (uint64_t)sub;
}
static inline uint64_t pack_fors(uint8_t pid, uint8_t dom, uint64_t leaf, uint32_t r, uint32_t idx) {
    return ((uint64_t)pid << 56) | ((uint64_t)dom << 52) | (leaf << 16) | ((uint64_t)r << 12) | (uint64_t)idx;
}
static inline uint64_t pack_wots(uint8_t pid, uint8_t dom, uint32_t layer, uint64_t gkp, uint32_t chain, uint32_t step) {
    return ((uint64_t)pid << 56) | ((uint64_t)dom << 52) | ((uint64_t)layer << 50) | (gkp << 12) | ((uint64_t)chain << 4) | (uint64_t)step;
}
static inline uint64_t pack_wots_otk(uint8_t pid, uint32_t layer, uint64_t gkp, uint32_t lv, uint32_t grp) {
    return ((uint64_t)pid << 56) | ((uint64_t)0xAu << 52) | ((uint64_t)layer << 50) | (gkp << 12) | ((uint64_t)lv << 8) | (uint64_t)grp;
}
static inline uint64_t pack_ht_node(uint8_t pid, uint32_t layer, uint64_t tree, uint32_t hid) {
    return ((uint64_t)pid << 56) | ((uint64_t)0xBu << 52) | ((uint64_t)layer << 50) | (tree << 16) | (uint64_t)hid;
}
static inline uint32_t heap_id(uint32_t h_max, uint32_t h, uint32_t u) {
    return (1u << (h_max - h)) + u;
}

static inline void call_prf(const uint32_t skw[8], uint64_t addr, uint8_t out[32]) {
    uint8_t buf[8];
    store64le(buf, addr);
    b3_keyed_1blk(skw, buf, 8, out, 32);
}
static inline void call_c1(const uint32_t pw[8], const uint8_t x[N_BYTES], uint64_t addr, uint8_t out[N_BYTES]) {
    uint8_t buf[N_BYTES + 8];
    memcpy(buf, x, N_BYTES);
    store64le(buf + N_BYTES, addr);
    b3_keyed_1blk(pw, buf, N_BYTES + 8, out, N_BYTES);
}
static inline void call_c2(const uint32_t pw[8], const uint8_t l[N_BYTES], const uint8_t r[N_BYTES],
                           uint64_t addr, uint8_t *out, size_t out_len) {
    uint8_t buf[2 * N_BYTES + 8];
    memcpy(buf, l, N_BYTES);
    memcpy(buf + N_BYTES, r, N_BYTES);
    store64le(buf + 2 * N_BYTES, addr);
    b3_keyed_1blk(pw, buf, 2 * N_BYTES + 8, out, out_len);
}

/* ---- Canonical binary odd-lift fold ---- */
static void bin_fold_wots(const uint32_t pw[8], uint32_t layer, uint64_t gkp,
                          const uint8_t in[WOTS_L][N_BYTES], uint8_t out[N_BYTES], uint64_t *cnt) {
    uint8_t cur[WOTS_L][N_BYTES], nxt[WOTS_L][N_BYTES];
    size_t m = WOTS_L;
    memcpy(cur, in, sizeof(cur));
    uint32_t lv = 0;
    while (m > 1) {
        size_t nm = 0;
        for (size_t i = 0; i + 1 < m; i += 2) {
            call_c2(pw, cur[i], cur[i + 1], pack_wots_otk(PID_128F, layer, gkp, lv, (uint32_t)nm), nxt[nm], N_BYTES);
            if (cnt) (*cnt)++;
            nm++;
        }
        if (m & 1u) memcpy(nxt[nm++], cur[m - 1], N_BYTES);
        memcpy(cur, nxt, nm * N_BYTES);
        m = nm;
        lv++;
    }
    memcpy(out, cur[0], N_BYTES);
}

static void bin_fold_fors(const uint32_t pw[8], uint64_t leaf,
                          const uint8_t in[FORS_K][N_BYTES], uint8_t out[N_BYTES], uint64_t *cnt) {
    uint8_t cur[FORS_K][N_BYTES], nxt[FORS_K][N_BYTES];
    size_t m = FORS_K;
    memcpy(cur, in, sizeof(cur));
    uint32_t lv = 0;
    while (m > 1) {
        size_t nm = 0;
        for (size_t i = 0; i + 1 < m; i += 2) {
            call_c2(pw, cur[i], cur[i + 1], pack_fors(PID_128F, 0x7u, leaf, lv, (uint32_t)nm), nxt[nm], N_BYTES);
            if (cnt) (*cnt)++;
            nm++;
        }
        if (m & 1u) memcpy(nxt[nm++], cur[m - 1], N_BYTES);
        memcpy(cur, nxt, nm * N_BYTES);
        m = nm;
        lv++;
    }
    memcpy(out, cur[0], N_BYTES);
}

/* ---- WOTS+ w = 4 (LSB-first 2-bit digits + LSB-first 4-digit base-4 checksum) ---- */
static void wots_digits(const uint8_t msg[N_BYTES], uint8_t d[WOTS_L]) {
    uint32_t csum = 0;
    for (size_t i = 0; i < WOTS_L1; i++) {
        uint8_t dig = (uint8_t)((msg[i >> 2] >> (2u * (i & 3u))) & 3u);
        d[i] = dig;
        csum += 3u - dig;
    }
    for (size_t j = 0; j < WOTS_L2; j++) d[WOTS_L1 + j] = (uint8_t)((csum >> (2u * j)) & 3u);
}

static void wots_gen_leaf(const uint32_t skw[8], const uint32_t pw[8], uint32_t layer, uint64_t gkp,
                          uint8_t leaf_pk[N_BYTES]) {
    uint8_t ends[WOTS_L][N_BYTES];
    for (uint32_t p = 0; p < WOTS_L / 2; p++) {
        uint8_t pair[32];
        call_prf(skw, pack_wots(PID_128F, 0x8u, layer, gkp, p, 0), pair);
        for (uint32_t k = 0; k < 2; k++) {
            uint32_t c = 2u * p + k;
            uint8_t x[N_BYTES];
            memcpy(x, pair + k * N_BYTES, N_BYTES);
            for (uint32_t s = 0; s < 3; s++) call_c1(pw, x, pack_wots(PID_128F, 0x9u, layer, gkp, c, s), x);
            memcpy(ends[c], x, N_BYTES);
        }
    }
    bin_fold_wots(pw, layer, gkp, ends, leaf_pk, NULL);
}

static void wots_sign(const uint32_t skw[8], const uint32_t pw[8], uint32_t layer, uint64_t gkp,
                      const uint8_t msg[N_BYTES], uint8_t sig_out[WOTS_L][N_BYTES]) {
    uint8_t dig[WOTS_L];
    wots_digits(msg, dig);
    for (uint32_t p = 0; p < WOTS_L / 2; p++) {
        uint8_t pair[32];
        call_prf(skw, pack_wots(PID_128F, 0x8u, layer, gkp, p, 0), pair);
        for (uint32_t k = 0; k < 2; k++) {
            uint32_t c = 2u * p + k;
            uint8_t x[N_BYTES];
            memcpy(x, pair + k * N_BYTES, N_BYTES);
            for (uint32_t s = 0; s < dig[c]; s++) call_c1(pw, x, pack_wots(PID_128F, 0x9u, layer, gkp, c, s), x);
            memcpy(sig_out[c], x, N_BYTES);
        }
    }
}

static void wots_verify_pk(const uint32_t pw[8], uint32_t layer, uint64_t gkp,
                           const uint8_t msg[N_BYTES], const uint8_t sig_in[WOTS_L][N_BYTES],
                           uint8_t pk_out[N_BYTES], uint64_t *cnt) {
    uint8_t dig[WOTS_L], ends[WOTS_L][N_BYTES];
    wots_digits(msg, dig);
    for (uint32_t c = 0; c < WOTS_L; c++) {
        uint8_t x[N_BYTES];
        memcpy(x, sig_in[c], N_BYTES);
        for (uint32_t s = dig[c]; s < 3; s++) {
            call_c1(pw, x, pack_wots(PID_128F, 0x9u, layer, gkp, c, s), x);
            if (cnt) (*cnt)++;
        }
        memcpy(ends[c], x, N_BYTES);
    }
    bin_fold_wots(pw, layer, gkp, ends, pk_out, cnt);
}

/* ---- 3-call disjoint 2-step H_msg (no K_vk, no root32) ---- */
static void h_msg_digest(const uint8_t P[32], const uint8_t R[32], const uint8_t *msg, size_t msg_len,
                         uint8_t digest[32]) {
    uint32_t pw[8];
    bytes_to_words8(P, pw);
    uint8_t buf[40], k_msg[32], h1[32];
    memcpy(buf, R, 32);
    store64le(buf + 32, pack_simple(PID_128F, 0x3u, 0));
    b3_keyed_1blk(pw, buf, 40, k_msg, 32);
    b3_keyed_hash(k_msg, msg, msg_len, h1);
    memcpy(buf, h1, 32);
    store64le(buf + 32, pack_simple(PID_128F, 0x2u, 0));
    b3_keyed_1blk(pw, buf, 40, digest, 32);
}

static uint64_t read_bits_le(const uint8_t *buf, size_t bit_off, size_t nbits) {
    uint64_t v = 0;
    for (size_t i = 0; i < nbits; i++) {
        size_t pos = bit_off + i;
        uint64_t bit = (buf[pos >> 3] >> (pos & 7u)) & 1u;
        v |= bit << i;
    }
    return v;
}

static void build_ht_layer(const uint32_t skw[8], const uint32_t pw[8], uint32_t layer, uint64_t tree,
                           uint32_t h_max, uint8_t *nodes, uint8_t root32[32]) {
    size_t n_leaves = (size_t)1u << h_max;
    for (size_t u = 0; u < n_leaves; u++) {
        uint64_t gkp = (tree << h_max) | (uint64_t)u;
        wots_gen_leaf(skw, pw, layer, gkp, nodes + (n_leaves + u) * N_BYTES);
    }
    for (uint32_t h = 1; h <= h_max; h++) {
        size_t cnt = (size_t)1u << (h_max - h);
        for (size_t u = 0; u < cnt; u++) {
            uint32_t hid = heap_id(h_max, h, (uint32_t)u);
            const uint8_t *L = nodes + (2 * hid) * N_BYTES;
            const uint8_t *R = nodes + (2 * hid + 1) * N_BYTES;
            if (layer == D_LAYERS - 1 && h == h_max) {
                call_c2(pw, L, R, pack_simple(PID_128F, 0xCu, 0), root32, 32);
            } else {
                call_c2(pw, L, R, pack_ht_node(PID_128F, layer, tree, hid), nodes + hid * N_BYTES, N_BYTES);
            }
        }
    }
}

static void sign_128f(const uint8_t sk[32], const uint8_t P[32], const uint8_t *l2_heap,
                      const uint8_t opt_rand[32], const uint8_t *msg, size_t msg_len,
                      uint8_t sig[SIG_LEN]) {
    uint32_t skw[8], pw[8];
    bytes_to_words8(sk, skw);
    bytes_to_words8(P, pw);

    uint8_t sk_prf[32], R[32];
    call_prf(skw, pack_simple(PID_128F, 0x0u, 0), sk_prf);
    uint8_t *rm_buf = (uint8_t *)malloc(32 + msg_len);
    memcpy(rm_buf, opt_rand, 32);
    if (msg_len) memcpy(rm_buf + 32, msg, msg_len);
    b3_keyed_hash(sk_prf, rm_buf, 32 + msg_len, R);
    free(rm_buf);

    uint8_t digest[32];
    h_msg_digest(P, R, msg, msg_len, digest);
    uint64_t leaf = read_bits_le(digest, 0, H_TOTAL);
    uint32_t fidx[FORS_K];
    for (uint32_t r = 0; r < FORS_K; r++) fidx[r] = (uint32_t)read_bits_le(digest, H_TOTAL + r * FORS_A, FORS_A);

    uint8_t fors_sk[FORS_K][N_BYTES];
    uint8_t fors_auth[FORS_A][FORS_K][N_BYTES];
    uint8_t fors_roots[FORS_K][N_BYTES];
    uint8_t *fheap = (uint8_t *)malloc((2 * FORS_T) * N_BYTES);
    for (uint32_t r = 0; r < FORS_K; r++) {
        for (uint32_t p = 0; p < FORS_T / 2; p++) {
            uint8_t pair[32];
            call_prf(skw, pack_fors(PID_128F, 0x4u, leaf, r, p), pair);
            for (uint32_t k = 0; k < 2; k++) {
                uint32_t idx = 2u * p + k;
                if (idx == fidx[r]) memcpy(fors_sk[r], pair + k * N_BYTES, N_BYTES);
                call_c1(pw, pair + k * N_BYTES, pack_fors(PID_128F, 0x5u, leaf, r, idx),
                        fheap + (FORS_T + idx) * N_BYTES);
            }
        }
        for (uint32_t h = 1; h <= FORS_A; h++) {
            uint32_t cnt = 1u << (FORS_A - h);
            for (uint32_t u = 0; u < cnt; u++) {
                uint32_t hid = heap_id(FORS_A, h, u);
                call_c2(pw, fheap + (2 * hid) * N_BYTES, fheap + (2 * hid + 1) * N_BYTES,
                        pack_fors(PID_128F, 0x6u, leaf, r, hid), fheap + hid * N_BYTES, N_BYTES);
            }
        }
        memcpy(fors_roots[r], fheap + 1 * N_BYTES, N_BYTES);
        uint32_t cur_pos = FORS_T + fidx[r];
        for (uint32_t h = 0; h < FORS_A; h++) {
            memcpy(fors_auth[h][r], fheap + (cur_pos ^ 1u) * N_BYTES, N_BYTES);
            cur_pos >>= 1;
        }
    }
    free(fheap);
    uint8_t ckpts[D_LAYERS][N_BYTES];
    bin_fold_fors(pw, leaf, fors_roots, ckpts[0], NULL);

    const uint32_t h_layers[D_LAYERS] = {H_L0, H_L1, H_L2, H_L3};
    uint8_t ht_auth[H_TOTAL][N_BYTES];
    uint8_t wots_sigs[D_LAYERS][WOTS_L][N_BYTES];
    uint64_t gkp = leaf;
    size_t auth_off = 0;
    for (uint32_t l = 0; l < D_LAYERS; l++) {
        uint32_t hl = h_layers[l];
        uint32_t idx_l = (uint32_t)(gkp & (((uint64_t)1u << hl) - 1u));
        uint64_t tree_l = gkp >> hl;
        wots_sign(skw, pw, l, gkp, ckpts[l], wots_sigs[l]);
        const uint8_t *heap_ptr = l2_heap;
        uint8_t *tmp_heap = NULL;
        if (l < D_LAYERS - 1) {
            tmp_heap = (uint8_t *)malloc(((size_t)2u << hl) * N_BYTES);
            build_ht_layer(skw, pw, l, tree_l, hl, tmp_heap, NULL);
            heap_ptr = tmp_heap;
            memcpy(ckpts[l + 1], heap_ptr + 1 * N_BYTES, N_BYTES);
        }
        uint32_t cur_pos = (1u << hl) + idx_l;
        for (uint32_t h = 0; h < hl; h++) {
            memcpy(ht_auth[auth_off++], heap_ptr + (cur_pos ^ 1u) * N_BYTES, N_BYTES);
            cur_pos >>= 1;
        }
        if (tmp_heap) free(tmp_heap);
        gkp = tree_l;
    }

    size_t off = 0;
    memcpy(sig + off, R, 32); off += 32;
    memcpy(sig + off, ckpts, sizeof(ckpts)); off += sizeof(ckpts);
    memcpy(sig + off, fors_sk, sizeof(fors_sk)); off += sizeof(fors_sk);
    memcpy(sig + off, fors_auth, sizeof(fors_auth)); off += sizeof(fors_auth);
    size_t ha_pos = 0;
    for (uint32_t l = 0; l < D_LAYERS; l++) {
        memcpy(sig + off, wots_sigs[l], sizeof(wots_sigs[l])); off += sizeof(wots_sigs[l]);
        size_t hl = h_layers[l];
        memcpy(sig + off, ht_auth + ha_pos, hl * N_BYTES); off += hl * N_BYTES;
        ha_pos += hl;
    }
    if (off != SIG_LEN) { fprintf(stderr, "FATAL sig len %zu\n", off); exit(1); }
}

static int verify_128f(const uint8_t vk[VK_LEN], const uint8_t *msg, size_t msg_len,
                       const uint8_t sig[SIG_LEN], uint64_t *pi_calls) {
    uint64_t cnt = 3;
    const uint8_t *P = vk;
    const uint8_t *root32 = vk + 32;
    uint32_t pw[8];
    bytes_to_words8(P, pw);

    const uint32_t h_layers_u[D_LAYERS] = {H_L0, H_L1, H_L2, H_L3};
    size_t off = 0;
    const uint8_t *R = sig + off; off += 32;
    uint8_t ckpts[D_LAYERS][N_BYTES];
    memcpy(ckpts, sig + off, sizeof(ckpts)); off += sizeof(ckpts);
    uint8_t fors_sk[FORS_K][N_BYTES];
    memcpy(fors_sk, sig + off, sizeof(fors_sk)); off += sizeof(fors_sk);
    uint8_t fors_auth[FORS_A][FORS_K][N_BYTES];
    memcpy(fors_auth, sig + off, sizeof(fors_auth)); off += sizeof(fors_auth);
    uint8_t ht_auth[H_TOTAL][N_BYTES];
    uint8_t wots_sigs[D_LAYERS][WOTS_L][N_BYTES];
    size_t ha_pos = 0;
    for (uint32_t l = 0; l < D_LAYERS; l++) {
        memcpy(wots_sigs[l], sig + off, sizeof(wots_sigs[l])); off += sizeof(wots_sigs[l]);
        size_t hl = h_layers_u[l];
        memcpy(ht_auth + ha_pos, sig + off, hl * N_BYTES); off += hl * N_BYTES;
        ha_pos += hl;
    }

    uint8_t digest[32];
    h_msg_digest(P, R, msg, msg_len, digest);
    uint64_t leaf = read_bits_le(digest, 0, H_TOTAL);
    uint32_t fidx[FORS_K];
    for (uint32_t r = 0; r < FORS_K; r++) fidx[r] = (uint32_t)read_bits_le(digest, H_TOTAL + r * FORS_A, FORS_A);

    uint8_t fors_roots[FORS_K][N_BYTES];
    for (uint32_t r = 0; r < FORS_K; r++) {
        uint8_t node[N_BYTES];
        call_c1(pw, fors_sk[r], pack_fors(PID_128F, 0x5u, leaf, r, fidx[r]), node);
        cnt++;
        uint32_t idx = fidx[r];
        for (uint32_t h = 1; h <= FORS_A; h++) {
            uint32_t u = idx >> 1;
            uint32_t hid = heap_id(FORS_A, h, u);
            if ((idx & 1u) == 0)
                call_c2(pw, node, fors_auth[h - 1][r], pack_fors(PID_128F, 0x6u, leaf, r, hid), node, N_BYTES);
            else
                call_c2(pw, fors_auth[h - 1][r], node, pack_fors(PID_128F, 0x6u, leaf, r, hid), node, N_BYTES);
            cnt++;
            idx = u;
        }
        memcpy(fors_roots[r], node, N_BYTES);
    }
    uint8_t got_fors_root[N_BYTES];
    bin_fold_fors(pw, leaf, fors_roots, got_fors_root, &cnt);
    if (memcmp(got_fors_root, ckpts[0], N_BYTES) != 0) return 0;

    const uint32_t h_layers[D_LAYERS] = {H_L0, H_L1, H_L2, H_L3};
    uint64_t gkp = leaf;
    size_t auth_off = 0;
    for (uint32_t l = 0; l < D_LAYERS; l++) {
        uint32_t hl = h_layers[l];
        uint32_t idx = (uint32_t)(gkp & (((uint64_t)1u << hl) - 1u));
        uint64_t tree = gkp >> hl;
        uint8_t node[N_BYTES];
        wots_verify_pk(pw, l, gkp, ckpts[l], wots_sigs[l], node, &cnt);
        for (uint32_t h = 1; h <= hl; h++) {
            uint32_t u = idx >> 1;
            uint32_t hid = heap_id(hl, h, u);
            const uint8_t *sib = ht_auth[auth_off++];
            if (l == D_LAYERS - 1 && h == hl) {
                uint8_t got_root32[32];
                if ((idx & 1u) == 0)
                    call_c2(pw, node, sib, pack_simple(PID_128F, 0xCu, 0), got_root32, 32);
                else
                    call_c2(pw, sib, node, pack_simple(PID_128F, 0xCu, 0), got_root32, 32);
                cnt++;
                if (memcmp(got_root32, root32, 32) != 0) return 0;
            } else {
                if ((idx & 1u) == 0)
                    call_c2(pw, node, sib, pack_ht_node(PID_128F, l, tree, hid), node, N_BYTES);
                else
                    call_c2(pw, sib, node, pack_ht_node(PID_128F, l, tree, hid), node, N_BYTES);
                cnt++;
            }
            idx = u;
        }
        if (l < D_LAYERS - 1 && memcmp(node, ckpts[l + 1], N_BYTES) != 0) return 0;
        gkp = tree;
    }
    if (pi_calls) *pi_calls = cnt;
    return 1;
}

static void print_hex(const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) printf("%02x", b[i]);
}

int main(void) {
    uint8_t sk[32], P[32], sk_prf[32], vk[VK_LEN];
    for (size_t i = 0; i < 32; i++) { sk[i] = (uint8_t)i; P[i] = (uint8_t)(0x20u + i); }
    uint32_t skw[8], pw[8];
    bytes_to_words8(sk, skw); bytes_to_words8(P, pw);
    call_prf(skw, pack_simple(PID_128F, 0x0u, 0), sk_prf);

    size_t top_leaves = (size_t)1u << H_L3;
    uint8_t *l2_heap = (uint8_t *)malloc((2 * top_leaves) * N_BYTES);
    uint8_t root32[32];
    build_ht_layer(skw, pw, D_LAYERS - 1, 0, H_L3, l2_heap, root32);
    memcpy(vk, P, 32); memcpy(vk + 32, root32, 32);

    uint8_t m0[1] = {0}, m1[64], m2[1024], or0[32], or2[32];
    memset(or0, 0, 32); memset(or2, 0xA5, 32);
    for (size_t i = 0; i < 64; i++) m1[i] = (uint8_t)i;
    for (size_t i = 0; i < 1024; i++) m2[i] = (uint8_t)((i * 37u + 11u) & 0xFFu);

    uint8_t sigs[3][SIG_LEN];
    uint64_t calls[3];
    sign_128f(sk, P, l2_heap, or0, m0, 0, sigs[0]);
    sign_128f(sk, P, l2_heap, or0, m1, 64, sigs[1]);
    sign_128f(sk, P, l2_heap, or2, m2, 1024, sigs[2]);

    if (!verify_128f(vk, m0, 0, sigs[0], &calls[0]) ||
        !verify_128f(vk, m1, 64, sigs[1], &calls[1]) ||
        !verify_128f(vk, m2, 1024, sigs[2], &calls[2])) {
        fprintf(stderr, "SELF-VERIFY FAILED!\n");
        return 1;
    }

    printf("{\n");
    printf("  \"profile\": \"BLINCS (SLINCS-128[BLAKE3])\",\n");
    printf("  \"pid\": \"0x67\",\n");
    printf("  \"n\": 16, \"w\": 4, \"L\": 68, \"layers\": [7, 7, 8, 12], \"fors_k\": 15, \"fors_a\": 10,\n");
    printf("  \"vk_bytes\": 64, \"sig_bytes\": 7632,\n");
    printf("  \"sk_seed\": \""); print_hex(sk, 32); printf("\",\n");
    printf("  \"pk_seed\": \""); print_hex(P, 32); printf("\",\n");
    printf("  \"sk_prf\": \""); print_hex(sk_prf, 32); printf("\",\n");
    printf("  \"vk\": \""); print_hex(vk, 64); printf("\",\n");
    printf("  \"vectors\": [\n");
    const uint8_t *ms[3] = {m0, m1, m2};
    const size_t mlens[3] = {0, 64, 1024};
    const uint8_t *ors[3] = {or0, or0, or2};
    for (int v = 0; v < 3; v++) {
        printf("    {\"id\": %d, \"msg_len\": %zu, \"msg\": \"", v, mlens[v]);
        print_hex(ms[v], mlens[v]);
        printf("\", \"opt_rand\": \""); print_hex(ors[v], 32);
        printf("\", \"verify_pi_calls\": %llu, \"sig\": \"", (unsigned long long)calls[v]);
        print_hex(sigs[v], SIG_LEN);
        printf("\"}%s\n", v < 2 ? "," : "");
    }
    printf("  ]\n}\n");
    free(l2_heap);
    return 0;
}
