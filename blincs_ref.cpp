// Independent clean-room C++17 reference & KAT cross-checker for BLINCS
// (`SLINCS-128[BLAKE3]`, rev 2026-12-22). Cross-checked byte-for-byte against `blincs_ref.py` & `b3sum`.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace blincs {

using Bytes = std::vector<uint8_t>;
using Key32 = std::array<uint8_t, 32>;
using Node16 = std::array<uint8_t, 16>;

static constexpr uint32_t IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};
static constexpr uint8_t MSG_PERM[16] = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};
static constexpr uint32_t F_CHUNK_START = 1u << 0;
static constexpr uint32_t F_CHUNK_END   = 1u << 1;
static constexpr uint32_t F_PARENT      = 1u << 2;
static constexpr uint32_t F_ROOT        = 1u << 3;
static constexpr uint32_t F_KEYED_HASH  = 1u << 4;

static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static inline uint32_t load_le32(const uint8_t* p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline uint64_t load_le64(const uint8_t* p) {
    return (uint64_t)load_le32(p) | ((uint64_t)load_le32(p + 4) << 32);
}
static inline void store_le32(uint8_t* p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}
static inline void store_le64(uint8_t* p, uint64_t v) {
    store_le32(p, (uint32_t)v); store_le32(p + 4, (uint32_t)(v >> 32));
}

static inline void g_fn(uint32_t s[16], int a, int b, int c, int d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx; s[d] = rotr32(s[d] ^ s[a], 16);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 12);
    s[a] = s[a] + s[b] + my; s[d] = rotr32(s[d] ^ s[a], 8);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 7);
}

static void compress_words(const uint32_t cv[8], const uint8_t blk[64], uint64_t counter,
                           uint32_t blen, uint32_t flags, uint32_t out[8]) {
    uint32_t m[16], s[16];
    for (int i = 0; i < 16; ++i) m[i] = load_le32(blk + 4 * i);
    for (int i = 0; i < 8; ++i) s[i] = cv[i];
    s[8] = IV[0]; s[9] = IV[1]; s[10] = IV[2]; s[11] = IV[3];
    s[12] = (uint32_t)counter; s[13] = (uint32_t)(counter >> 32);
    s[14] = blen; s[15] = flags;
    for (int r = 0; r < 7; ++r) {
        g_fn(s, 0,4, 8,12, m[0],m[1]);  g_fn(s, 1,5, 9,13, m[2],m[3]);
        g_fn(s, 2,6,10,14, m[4],m[5]);  g_fn(s, 3,7,11,15, m[6],m[7]);
        g_fn(s, 0,5,10,15, m[8],m[9]);  g_fn(s, 1,6,11,12, m[10],m[11]);
        g_fn(s, 2,7, 8,13, m[12],m[13]); g_fn(s, 3,4, 9,14, m[14],m[15]);
        if (r < 6) {
            uint32_t nm[16];
            for (int i = 0; i < 16; ++i) nm[i] = m[MSG_PERM[i]];
            memcpy(m, nm, sizeof(m));
        }
    }
    for (int i = 0; i < 8; ++i) out[i] = s[i] ^ s[i + 8];
}

static Key32 keyed_hash(const Key32& key, const uint8_t* msg, size_t len) {
    uint32_t kw[8];
    for (int i = 0; i < 8; ++i) kw[i] = load_le32(key.data() + 4 * i);
    if (len <= 64) {
        uint8_t blk[64] = {0};
        if (len) memcpy(blk, msg, len);
        uint32_t out[8];
        compress_words(kw, blk, 0, (uint32_t)len, F_KEYED_HASH | F_CHUNK_START | F_CHUNK_END | F_ROOT, out);
        Key32 res;
        for (int i = 0; i < 8; ++i) store_le32(res.data() + 4 * i, out[i]);
        return res;
    }
    std::vector<std::array<uint32_t, 8>> stack;
    size_t pos = 0;
    uint64_t chunk_ctr = 0;
    while (pos < len) {
        size_t clen = std::min<size_t>(1024, len - pos);
        const uint8_t* cp = msg + pos;
        pos += clen;
        bool is_last = (pos == len);
        bool single = (chunk_ctr == 0 && is_last);
        std::array<uint32_t, 8> cv;
        memcpy(cv.data(), kw, 32);
        size_t nblks = (clen + 63) / 64;
        for (size_t bi = 0; bi < nblks; ++bi) {
            size_t bl = std::min<size_t>(64, clen - 64 * bi);
            uint8_t blk[64] = {0};
            memcpy(blk, cp + 64 * bi, bl);
            uint32_t fl = F_KEYED_HASH;
            if (bi == 0) fl |= F_CHUNK_START;
            if (bi + 1 == nblks) { fl |= F_CHUNK_END; if (single) fl |= F_ROOT; }
            uint32_t nxt[8];
            compress_words(cv.data(), blk, chunk_ctr, (uint32_t)bl, fl, nxt);
            memcpy(cv.data(), nxt, 32);
        }
        if (single) {
            Key32 res;
            for (int i = 0; i < 8; ++i) store_le32(res.data() + 4 * i, cv[i]);
            return res;
        }
        chunk_ctr++;
        uint64_t tc = chunk_ctr;
        auto parent_merge = [&](const std::array<uint32_t, 8>& l, const std::array<uint32_t, 8>& r, bool root) {
            uint8_t pblk[64];
            for (int i = 0; i < 8; ++i) store_le32(pblk + 4 * i, l[i]);
            for (int i = 0; i < 8; ++i) store_le32(pblk + 32 + 4 * i, r[i]);
            std::array<uint32_t, 8> out;
            compress_words(kw, pblk, 0, 64, F_KEYED_HASH | F_PARENT | (root ? F_ROOT : 0u), out.data());
            return out;
        };
        if (!is_last) {
            while ((tc & 1u) == 0) {
                auto left = stack.back(); stack.pop_back();
                cv = parent_merge(left, cv, false);
                tc >>= 1;
            }
            stack.push_back(cv);
        } else {
            while (stack.size() > 1) {
                auto left = stack.back(); stack.pop_back();
                cv = parent_merge(left, cv, false);
            }
            auto left = stack.back(); stack.pop_back();
            auto out = parent_merge(left, cv, true);
            Key32 res;
            for (int i = 0; i < 8; ++i) store_le32(res.data() + 4 * i, out[i]);
            return res;
        }
    }
    std::abort();
}

// Mix64*: byte-aligned GL(2, F_2) unit-det 16-XOR 64-byte bijection
static inline void rotl128_bytes(const uint8_t in[16], int s, uint8_t out[16]) {
    s &= 15;
    for (int j = 0; j < 16; ++j) out[j] = in[(j - s) & 15];
}
static inline void xor_into(uint8_t dst[16], const uint8_t src[16]) {
    for (int j = 0; j < 16; ++j) dst[j] ^= src[j];
}

static void mix64_star(const uint8_t in[64], uint8_t out[64]) {
    const uint8_t *c0 = in, *c1 = in + 16, *c2 = in + 32, *c3 = in + 48;
    uint8_t a0[16], a1[16], a2[16], a3[16], tmp[16];
    memcpy(a2, c2, 16); xor_into(a2, c0);
    rotl128_bytes(c1, 4, tmp); xor_into(a2, tmp);
    rotl128_bytes(c1, 1, tmp); xor_into(a2, tmp);

    memcpy(a3, c3, 16); rotl128_bytes(c0, 8, tmp); xor_into(a3, tmp); xor_into(a3, c1);

    memcpy(a0, c0, 16);
    for (int s : {6, 13, 15}) { rotl128_bytes(a2, s, tmp); xor_into(a0, tmp); }
    for (int s : {7, 11, 15}) { rotl128_bytes(a3, s, tmp); xor_into(a0, tmp); }

    memcpy(a1, c1, 16);
    for (int s : {4, 12})     { rotl128_bytes(a2, s, tmp); xor_into(a1, tmp); }
    for (int s : {1, 5, 10})  { rotl128_bytes(a3, s, tmp); xor_into(a1, tmp); }

    memcpy(out, a0, 16); memcpy(out + 16, a1, 16); memcpy(out + 32, a2, 16); memcpy(out + 48, a3, 16);
}

static Key32 blake3_hash_unkeyed(const uint8_t* msg, size_t len) {
    uint32_t kw[8];
    for (int i = 0; i < 8; ++i) kw[i] = IV[i];
    if (len <= 64) {
        uint8_t blk[64] = {0};
        if (len) memcpy(blk, msg, len);
        uint32_t out[8];
        compress_words(kw, blk, 0, (uint32_t)len, F_CHUNK_START | F_CHUNK_END | F_ROOT, out);
        Key32 res;
        for (int i = 0; i < 8; ++i) store_le32(res.data() + 4 * i, out[i]);
        return res;
    }
    std::vector<std::array<uint32_t, 8>> stack;
    size_t pos = 0; uint64_t cc = 0;
    while (pos < len) {
        size_t clen = std::min<size_t>(1024, len - pos);
        const uint8_t* chunk = msg + pos; pos += clen;
        bool is_last = (pos == len), is_single = (cc == 0 && is_last);
        uint32_t cv[8]; memcpy(cv, kw, sizeof(cv));
        size_t blocks = (clen + 63) / 64; if (blocks == 0) blocks = 1;
        for (size_t bi = 0; bi < blocks; ++bi) {
            size_t blen = std::min<size_t>(64, clen - bi * 64);
            uint8_t blk[64] = {0};
            if (blen) memcpy(blk, chunk + bi * 64, blen);
            uint32_t fl = 0;
            if (bi == 0) fl |= F_CHUNK_START;
            if (bi + 1 == blocks) { fl |= F_CHUNK_END; if (is_single) fl |= F_ROOT; }
            uint32_t nxt[8]; compress_words(cv, blk, cc, (uint32_t)blen, fl, nxt);
            memcpy(cv, nxt, sizeof(cv));
        }
        if (is_single) { Key32 res; for (int i = 0; i < 8; ++i) store_le32(res.data() + 4 * i, cv[i]); return res; }
        ++cc; uint64_t tc = cc;
        if (!is_last) {
            while ((tc & 1u) == 0) {
                auto left = stack.back(); stack.pop_back();
                uint8_t pblk[64];
                for (int i = 0; i < 8; ++i) { store_le32(pblk + 4 * i, left[i]); store_le32(pblk + 32 + 4 * i, cv[i]); }
                uint32_t nxt[8]; compress_words(kw, pblk, 0, 64, F_PARENT, nxt);
                memcpy(cv, nxt, sizeof(cv)); tc >>= 1;
            }
            std::array<uint32_t, 8> arr; memcpy(arr.data(), cv, sizeof(cv)); stack.push_back(arr);
        } else {
            while (stack.size() > 1) {
                auto left = stack.back(); stack.pop_back();
                uint8_t pblk[64];
                for (int i = 0; i < 8; ++i) { store_le32(pblk + 4 * i, left[i]); store_le32(pblk + 32 + 4 * i, cv[i]); }
                uint32_t nxt[8]; compress_words(kw, pblk, 0, 64, F_PARENT, nxt);
                memcpy(cv, nxt, sizeof(cv));
            }
            auto left = stack.back(); stack.pop_back();
            uint8_t pblk[64];
            for (int i = 0; i < 8; ++i) { store_le32(pblk + 4 * i, left[i]); store_le32(pblk + 32 + 4 * i, cv[i]); }
            uint32_t out[8]; compress_words(kw, pblk, 0, 64, F_PARENT | F_ROOT, out);
            Key32 res; for (int i = 0; i < 8; ++i) store_le32(res.data() + 4 * i, out[i]); return res;
        }
    }
    throw std::runtime_error("unreachable");
}

static bool ct_eq16(const uint8_t* a, const uint8_t* b) {
    uint8_t diff = 0;
    for (int i = 0; i < 16; ++i) diff |= (uint8_t)(a[i] ^ b[i]);
    return diff == 0;
}

static Key32 thash_block_raw32(const Key32& key, const uint8_t* data, size_t len, uint64_t tweak) {
    if (len > 64 || tweak >= (1ULL << 58)) throw std::invalid_argument("invalid thash_block_raw32");
    uint32_t kw[8], out[8];
    for (int i = 0; i < 8; ++i) kw[i] = load_le32(key.data() + 4 * i);
    uint8_t blk[64] = {0};
    if (len) memcpy(blk, data, len);
    compress_words(kw, blk, tweak, (uint32_t)len, F_KEYED_HASH | F_CHUNK_START | F_CHUNK_END | F_ROOT, out);
    Key32 res;
    for (int i = 0; i < 8; ++i) store_le32(res.data() + 4 * i, out[i]);
    return res;
}

static Key32 thash_block32(const Key32& key, const uint8_t* data, size_t len, uint64_t tweak) {
    if (len > 64) throw std::invalid_argument("thash_block32 len > 64");
    uint8_t padded[64] = {0}, mixed[64];
    if (len) memcpy(padded, data, len);
    mix64_star(padded, mixed);
    return thash_block_raw32(key, mixed, 64, tweak);
}

static Node16 thash_block16(const Key32& key, const uint8_t* data, size_t len, uint64_t tweak) {
    Key32 full = thash_block32(key, data, len, tweak);
    Node16 res;
    memcpy(res.data(), full.data(), 16);
    return res;
}

// Tweaks (`[57:56]` 2-bit prefix, zero Double, zero pass bit)
static inline uint64_t t_wots_chain(uint64_t l, uint64_t pos, uint64_t c, uint64_t step) {
    return (1ULL << 54) | (0ULL << 51) | (l << 49) | (pos << 9) | (c << 2) | step;
}
static inline uint64_t t_wots_prf(uint64_t l, uint64_t pos, uint64_t grp) {
    return (1ULL << 54) | (1ULL << 51) | (l << 49) | (pos << 7) | grp;
}
static inline uint64_t t_wots_fold(uint64_t l, uint64_t pos, uint64_t st) {
    return (1ULL << 54) | (2ULL << 51) | (l << 49) | (pos << 6) | st;
}
static inline uint64_t t_fors_fold(uint64_t J, uint64_t st) {
    return (1ULL << 54) | (3ULL << 51) | (J << 4) | st;
}
static inline uint64_t t_ht_node(uint64_t l, uint64_t tree, int hl, int h, uint64_t u) {
    uint64_t heap_slot = (1ULL << (hl - h)) | u;
    return (1ULL << 54) | (4ULL << 51) | (l << 40) | ((tree << hl) | heap_slot);
}
static inline uint64_t t_kdf(uint64_t dom, uint64_t tag = 0) {
    return (1ULL << 54) | (5ULL << 51) | (dom << 47) | tag;
}
static inline uint64_t t_fors_prf(uint64_t J, uint64_t i, uint64_t pair) {
    return (1ULL << 56) | (J << 15) | (i << 11) | pair;
}
static inline uint64_t t_fors_leaf(uint64_t J, uint64_t i, uint64_t idx) {
    return (2ULL << 56) | (J << 15) | (i << 11) | idx;
}
static inline uint64_t t_fors_node(uint64_t J, uint64_t i, int h, uint64_t u) {
    return (3ULL << 56) | (J << 16) | (i << 12) | ((uint64_t)h << 9) | u;
}

// Self-describing 4-byte VK shape header (hypertree geometry; a = 11 locked)
struct VKShape {
    std::vector<int> heights;
    int d() const { return (int)heights.size(); }
    int H() const { int s = 0; for (int h : heights) s += h; return s; }
    bool is_valid() const {
        if (d() < 1 || d() > 4) return false;
        int sum = 0;
        for (int h : heights) {
            if (h < 1 || h > 40) return false;
            sum += h;
        }
        return sum >= 8 && sum <= 40;
    }
    uint32_t pack_u32() const {
        if (!is_valid()) throw std::invalid_argument("invalid VKShape");
        uint32_t hs[4] = {0,0,0,0};
        for (size_t i = 0; i < heights.size(); ++i) hs[i] = (uint32_t)heights[i];
        return ((uint32_t)(d() - 1)) |
               (hs[0] << 2) | (hs[1] << 8) | (hs[2] << 14) | (hs[3] << 20);
    }
    std::array<uint8_t, 4> pack_bytes() const {
        std::array<uint8_t, 4> out;
        store_le32(out.data(), pack_u32());
        return out;
    }
    static bool unpack_bytes(const uint8_t* b4, VKShape& out) {
        uint32_t v = load_le32(b4);
        if ((v >> 26) != 0) return false;
        int dd = (int)(v & 3u) + 1;
        std::vector<int> hs;
        for (int i = 0; i < 4; ++i) {
            int h = (int)((v >> (2 + 6 * i)) & 0x3Fu);
            if (i < dd) hs.push_back(h);
            else if (h != 0) return false;
        }
        out.heights = std::move(hs);
        return out.is_valid();
    }
    bool is_core() const {
        return heights.size() == 3 && heights[0] == 8 && heights[1] == 8 && heights[2] == 14;
    }
    size_t sig_bytes() const { return 4128u + 16u * ((size_t)d() * 64u + (size_t)H()); }
};

static uint64_t comb_u64(uint64_t x, uint64_t m) {
    if (m > x) return 0;
    uint64_t mp = std::min(m, x - m), res = 1;
    for (uint64_t i = 1; i <= mp; ++i) res = (res * (x - mp + i)) / i;
    return res;
}
static std::vector<int> unrank_comb(int n, int k, uint64_t r) {
    uint64_t top = (uint64_t)(n - 1);
    std::vector<int> out(k);
    for (int j = k - 1; j >= 0; --j) {
        uint64_t m = (uint64_t)(j + 1), x = top;
        uint64_t c = comb_u64(x, m);
        while (c > r) { c = (c * (x - m)) / x; --x; }
        out[j] = (int)x; r -= c;
        if (j > 0) top = x - 1;
    }
    return out;
}
static std::array<int, 64> wots_mt_unrank(const Node16& d) {
    uint64_t lo = load_le64(d.data()), hi = load_le64(d.data() + 8);
    uint64_t rs[4] = {
        lo & ((1ULL << 57) - 1),
        ((lo >> 57) | (hi << 7)) & ((1ULL << 35) - 1),
        (hi >> 28) & ((1ULL << 24) - 1),
        (hi >> 52) & ((1ULL << 12) - 1)
    };
    const int ks[4] = {23, 14, 12, 9};
    std::vector<int> avail(64);
    for (int i = 0; i < 64; ++i) avail[i] = i;
    std::array<int, 64> v; v.fill(4);
    for (int b = 0; b < 4; ++b) {
        auto picks = unrank_comb((int)avail.size(), ks[b], rs[b]);
        std::vector<bool> rm(avail.size(), false);
        for (int p : picks) { v[avail[p]] = b; rm[p] = true; }
        std::vector<int> nxt;
        for (size_t i = 0; i < avail.size(); ++i) if (!rm[i]) nxt.push_back(avail[i]);
        avail = std::move(nxt);
    }
    return v;
}

static Node16 quad_fold16(const Key32& P, const Node16 roots[16], uint64_t J) {
    Node16 a[4];
    for (int q = 0; q < 4; ++q) {
        uint8_t blk[64];
        for (int i = 0; i < 4; ++i) memcpy(blk + 16 * i, roots[4 * q + i].data(), 16);
        a[q] = thash_block16(P, blk, 64, t_fors_fold(J, (uint64_t)q));
    }
    uint8_t blk[64];
    for (int i = 0; i < 4; ++i) memcpy(blk + 16 * i, a[i].data(), 16);
    return thash_block16(P, blk, 64, t_fors_fold(J, 4));
}

static Node16 quad_fold64(const Key32& P, const Node16 ys[64], uint64_t l, uint64_t pos) {
    Node16 b[16], e[4];
    for (int q = 0; q < 16; ++q) {
        uint8_t blk[64];
        for (int i = 0; i < 4; ++i) memcpy(blk + 16 * i, ys[4 * q + i].data(), 16);
        b[q] = thash_block16(P, blk, 64, t_wots_fold(l, pos, (uint64_t)q));
    }
    for (int q = 0; q < 4; ++q) {
        uint8_t blk[64];
        for (int i = 0; i < 4; ++i) memcpy(blk + 16 * i, b[4 * q + i].data(), 16);
        e[q] = thash_block16(P, blk, 64, t_wots_fold(l, pos, 16 + (uint64_t)q));
    }
    uint8_t blk[64];
    for (int i = 0; i < 4; ++i) memcpy(blk + 16 * i, e[i].data(), 16);
    return thash_block16(P, blk, 64, t_wots_fold(l, pos, 20));
}

static Node16 wots_pk(const Key32& sk_seed, const Key32& P, uint64_t l, uint64_t pos) {
    Node16 ys[64];
    for (int pair = 0; pair < 32; ++pair) {
        Key32 q = thash_block_raw32(sk_seed, nullptr, 0, t_wots_prf(l, pos, (uint64_t)pair));
        for (int r = 0; r < 2; ++r) {
            int c = 2 * pair + r;
            Node16 x; memcpy(x.data(), q.data() + 16 * r, 16);
            for (int st = 0; st < 4; ++st) x = thash_block16(P, x.data(), 16, t_wots_chain(l, pos, (uint64_t)c, (uint64_t)st));
            ys[c] = x;
        }
    }
    return quad_fold64(P, ys, l, pos);
}

static Bytes wots_sign(const Key32& sk_seed, const Key32& P,
                       const Node16& d, uint64_t l, uint64_t pos) {
    auto v = wots_mt_unrank(d);
    Bytes sig(1024);
    for (int pair = 0; pair < 32; ++pair) {
        Key32 q = thash_block_raw32(sk_seed, nullptr, 0, t_wots_prf(l, pos, (uint64_t)pair));
        for (int r = 0; r < 2; ++r) {
            int c = 2 * pair + r, cut = 4 - v[c];
            Node16 x; memcpy(x.data(), q.data() + 16 * r, 16);
            for (int st = 0; st < cut; ++st)
                x = thash_block16(P, x.data(), 16, t_wots_chain(l, pos, (uint64_t)c, (uint64_t)st));
            memcpy(sig.data() + 16 * c, x.data(), 16);
        }
    }
    return sig;
}

static std::pair<Node16, Bytes> wots_sign_capture(const Key32& sk_seed, const Key32& P,
                                                  const Node16& d, uint64_t l, uint64_t pos) {
    auto v = wots_mt_unrank(d);
    Node16 ys[64];
    Bytes sig(1024);
    for (int pair = 0; pair < 32; ++pair) {
        Key32 q = thash_block_raw32(sk_seed, nullptr, 0, t_wots_prf(l, pos, (uint64_t)pair));
        for (int r = 0; r < 2; ++r) {
            int c = 2 * pair + r, cut = 4 - v[c];
            Node16 x, cap; memcpy(x.data(), q.data() + 16 * r, 16);
            for (int st = 0; st < 4; ++st) {
                if (st == cut) cap = x;
                x = thash_block16(P, x.data(), 16, t_wots_chain(l, pos, (uint64_t)c, (uint64_t)st));
            }
            if (cut == 4) cap = x;
            memcpy(sig.data() + 16 * c, cap.data(), 16);
            ys[c] = x;
        }
    }
    return {quad_fold64(P, ys, l, pos), std::move(sig)};
}

static Node16 wots_verify_pk(const Key32& P, const Node16& d, const uint8_t* sig, uint64_t l, uint64_t pos) {
    auto v = wots_mt_unrank(d);
    Node16 ys[64];
    for (int c = 0; c < 64; ++c) {
        Node16 x; memcpy(x.data(), sig + 16 * c, 16);
        for (int st = 4 - v[c]; st < 4; ++st)
            x = thash_block16(P, x.data(), 16, t_wots_chain(l, pos, (uint64_t)c, (uint64_t)st));
        ys[c] = x;
    }
    return quad_fold64(P, ys, l, pos);
}

static Bytes ctx_frame(const Bytes& ctx, const Bytes& msg) {
    if (ctx.size() > 255u) throw std::invalid_argument("ctx length > 255");
    Bytes out;
    out.reserve(2 + ctx.size() + msg.size());
    out.push_back(0x00);
    out.push_back((uint8_t)ctx.size());
    out.insert(out.end(), ctx.begin(), ctx.end());
    out.insert(out.end(), msg.begin(), msg.end());
    return out;
}

static void parse_digest(const VKShape& sh, const Key32& X, std::array<uint32_t, 16>& fidx, uint64_t& J) {
    auto get_bits = [&](int bit_off, int width) -> uint64_t {
        uint64_t val = 0;
        for (int b = 0; b < width; ++b) {
            int p = bit_off + b;
            uint64_t bit = (X[p >> 3] >> (p & 7)) & 1u;
            val |= (bit << b);
        }
        return val;
    };
    for (int i = 0; i < 16; ++i) fidx[i] = (uint32_t)get_bits(i * 11, 11);
    J = get_bits(176, sh.H());
}

template <typename NodeFn>
static std::vector<std::vector<Node16>> build_merkle(std::vector<Node16> leaves, NodeFn node_fn) {
    std::vector<std::vector<Node16>> lvls;
    lvls.push_back(std::move(leaves));
    int h = 0;
    while (lvls.back().size() > 1) {
        const auto& cur = lvls.back();
        ++h;
        std::vector<Node16> nxt(cur.size() / 2);
        for (size_t u = 0; u < nxt.size(); ++u) nxt[u] = node_fn(h, (uint64_t)u, cur[2 * u], cur[2 * u + 1]);
        lvls.push_back(std::move(nxt));
    }
    return lvls;
}

static Bytes auth_path(const std::vector<std::vector<Node16>>& lvls, uint64_t idx) {
    Bytes out;
    for (size_t h = 0; h + 1 < lvls.size(); ++h) {
        const auto& sib = lvls[h][idx ^ 1u];
        out.insert(out.end(), sib.begin(), sib.end());
        idx >>= 1;
    }
    return out;
}

struct SubtreeCache {
    std::vector<std::vector<Node16>> top_levels;
    int h_min = 0;
    int64_t active_epoch = -1;
    std::vector<std::vector<Node16>> epoch_levels;
};

static Node16 verify_ht_path(const Key32& P, const Node16& start_node, const uint8_t* auth,
                             uint64_t l, uint64_t tree, int hl, uint64_t leaf, int h_start) {
    Node16 y = start_node;
    uint64_t idx = leaf >> h_start;
    size_t off = 0;
    for (int h = h_start + 1; h <= hl; ++h) {
        uint8_t blk[32];
        if (idx & 1u) { memcpy(blk, auth + off, 16); memcpy(blk + 16, y.data(), 16); }
        else          { memcpy(blk, y.data(), 16); memcpy(blk + 16, auth + off, 16); }
        off += 16;
        idx >>= 1;
        y = thash_block16(P, blk, 32, t_ht_node(l, tree, hl, h, idx));
    }
    return y;
}

static Key32 derive_audit_key(const Key32& sk_prf) {
    return thash_block32(sk_prf, nullptr, 0, t_kdf(0xE, 2));
}

static std::pair<uint32_t, uint64_t> audit_decrypt_r(const Key32& ak, const uint8_t* r32) {
    Key32 mask32 = thash_block32(ak, r32, 20, t_kdf(0xE, 3));
    uint8_t plain[8];
    for (int i = 0; i < 8; ++i) plain[i] = r32[20 + i] ^ mask32[i];
    uint64_t v = 0;
    for (int i = 0; i < 8; ++i) v |= ((uint64_t)plain[i]) << (8 * i);
    uint32_t dev = (uint32_t)((v >> 40) & 0xFFFFFFULL);
    uint64_t cnt = v & ((1ULL << 40) - 1ULL);
    return {dev, cnt};
}

static std::string classify_audit(bool has_prev, uint32_t prev_dev, uint64_t prev_cnt,
                                  uint32_t cur_dev, uint64_t cur_cnt) {
    if (cur_dev == 0) return "invalidDevice";
    if (!has_prev) return "firstObserved";
    if (cur_dev != prev_dev) return "otherDevice";
    if (cur_cnt <= prev_cnt) return "localRollback";
    if (cur_cnt == prev_cnt + 1) return "monotonicNext";
    return "unobservedGap";
}

struct ShapeKeys { Key32 P, sk_tree, sk_prf; };

static ShapeKeys derive_shape_keys(const Key32& master_seed, const VKShape& sh) {
    auto s4 = sh.pack_bytes();
    Key32 P = thash_block32(master_seed, s4.data(), 4, t_kdf(0xE, 4));
    uint8_t ps4[36]; memcpy(ps4, P.data(), 32); memcpy(ps4 + 32, s4.data(), 4);
    Key32 sk_tree = thash_block32(master_seed, ps4, 36, t_kdf(0xE, 1));
    Key32 sk_prf  = thash_block32(master_seed, ps4, 36, t_kdf(0xE, 0));
    return {P, sk_tree, sk_prf};
}

static std::pair<Bytes, SubtreeCache> keygen(const Key32& master_seed, const VKShape& sh) {
    auto ks = derive_shape_keys(master_seed, sh);
    int top_l = sh.d() - 1, h_top = sh.heights[top_l];
    size_t n = 1ULL << h_top;
    std::vector<Node16> leaves(n);
    for (size_t i = 0; i < n; ++i) leaves[i] = wots_pk(ks.sk_tree, ks.P, (uint64_t)top_l, (uint64_t)i);
    auto lvls = build_merkle(std::move(leaves), [&](int h, uint64_t u, const Node16& l, const Node16& r) {
        uint8_t blk[32]; memcpy(blk, l.data(), 16); memcpy(blk + 16, r.data(), 16);
        return thash_block16(ks.P, blk, 32, t_ht_node((uint64_t)top_l, 0, h_top, h, u));
    });
    Bytes vk(52);
    memcpy(vk.data(), ks.P.data(), 32);
    memcpy(vk.data() + 32, lvls.back()[0].data(), 16);
    auto s4 = sh.pack_bytes();
    memcpy(vk.data() + 48, s4.data(), 4);
    return {std::move(vk), SubtreeCache{std::move(lvls), 0, -1, {}}};
}

static std::pair<Bytes, uint32_t> sign(
    const Key32& master_seed, const Bytes& vk, const VKShape& sh,
    const Key32& opt_rand, const Bytes& ctx, const Bytes& msg,
    SubtreeCache* cache, std::vector<uint8_t>* slot_bitmap,
    uint32_t device_id, uint64_t count, uint32_t max_tries = 0
) {
    if (!sh.is_valid()) throw std::invalid_argument("invalid shape");
    if (vk.size() != 52) throw std::invalid_argument("vk must be 52 bytes");
    if (ctx.size() > 255u) throw std::invalid_argument("ctx length > 255");
    if (device_id == 0 && count != 0) throw std::invalid_argument("device_id=0 with nonzero count");
    auto ks = derive_shape_keys(master_seed, sh);
    const Key32& P = ks.P;
    const Key32& sk_tree = ks.sk_tree;
    const Key32& sk_prf = ks.sk_prf;
    if (memcmp(vk.data(), P.data(), 32) != 0) throw std::invalid_argument("VK public seed mismatch");
    Node16 root; memcpy(root.data(), vk.data() + 32, 16);
    auto s4 = sh.pack_bytes();
    if (memcmp(vk.data() + 48, s4.data(), 4) != 0) throw std::invalid_argument("VK shape4 mismatch");
    int top_hl = sh.heights[sh.d() - 1];
    if (cache && !cache->top_levels.empty()) {
        if ((int)cache->top_levels.size() != top_hl + 1)
            throw std::invalid_argument("invalid top_levels height");
        if (cache->h_min < 0 || cache->h_min > top_hl)
            throw std::invalid_argument("invalid h_min");
        if (!ct_eq16(cache->top_levels.back()[0].data(), root.data()))
            throw std::invalid_argument("C1 cache root mismatch");
    }
    if (cache && cache->active_epoch >= 0) {
        if (sh.d() != 2) throw std::invalid_argument("Epoch-Pinned requires d = 2");
        if ((uint64_t)cache->active_epoch >= (1ULL << sh.heights[1]))
            throw std::invalid_argument("active_epoch out of range");
        if (slot_bitmap) {
            size_t need = ((1ULL << sh.heights[0]) + 7ULL) / 8ULL;
            if (slot_bitmap->size() < need) throw std::invalid_argument("slot_bitmap undersized");
        }
        if (!cache->epoch_levels.empty() && (int)cache->epoch_levels.size() != sh.heights[0] + 1)
            throw std::invalid_argument("invalid epoch_levels height");
    }
    if (max_tries == 0) {
        if (sh.d() == 2) {
            int shift = sh.heights[1] + 8;
            max_tries = (shift >= 32) ? 0xFFFFFFFFu : (1u << shift);
        } else {
            max_tries = (1u << 20);
        }
    }

    uint8_t meta8[8] = {0};
    if (device_id != 0) {
        if (device_id >= (1u << 24) || count >= ((1ULL << 40) - 1))
            throw std::invalid_argument("invalid audit metadata");
        store_le64(meta8, (((uint64_t)device_id) << 40) | count);
    }

    Bytes cf = ctx_frame(ctx, msg);
    Bytes salt_payload(8 + cf.size());
    memcpy(salt_payload.data(), meta8, 8);
    memcpy(salt_payload.data() + 8, cf.data(), cf.size());

    Key32 k_in = thash_block32(sk_prf, opt_rand.data(), 32, t_kdf(0x3, 0));
    Key32 d_salt = keyed_hash(k_in, salt_payload.data(), salt_payload.size());
    uint8_t out_in[64]; memcpy(out_in, d_salt.data(), 32); memcpy(out_in + 32, opt_rand.data(), 32);
    Key32 out32 = thash_block32(sk_prf, out_in, 64, t_kdf(0x2, 0));

    uint32_t r0 = load_le32(out32.data() + 28);
    uint8_t r_msg[28];
    if (device_id != 0) {
        Key32 ak = thash_block32(sk_prf, nullptr, 0, t_kdf(0xE, 2));
        Key32 mask32 = thash_block32(ak, out32.data(), 20, t_kdf(0xE, 3));
        memcpy(r_msg, out32.data(), 20);
        for (int i = 0; i < 8; ++i) r_msg[20 + i] = meta8[i] ^ mask32[i];
    } else {
        memcpy(r_msg, out32.data(), 28);
    }

    uint8_t kmsg_in[48];
    memcpy(kmsg_in, r_msg, 28); memcpy(kmsg_in + 28, s4.data(), 4); memcpy(kmsg_in + 32, root.data(), 16);
    Key32 k_msg = thash_block32(P, kmsg_in, 48, t_kdf(0xC, 0));
    Key32 D = keyed_hash(k_msg, cf.data(), cf.size());

    uint32_t ctr = 0;
    Key32 R, X;
    std::array<uint32_t, 16> fidx;
    uint64_t J = 0;
    uint8_t x_in[64]; memcpy(x_in, D.data(), 32);
    while (true) {
        memcpy(R.data(), r_msg, 28);
        store_le32(R.data() + 28, r0 ^ ctr);
        memcpy(x_in + 32, R.data(), 32);
        X = thash_block32(P, x_in, 64, t_kdf(0x1, 0));
        parse_digest(sh, X, fidx, J);
        if (cache && cache->active_epoch >= 0) {
            int h0 = sh.heights[0];
            uint64_t ep = J >> h0, sl = J & ((1ULL << h0) - 1);
            if ((int64_t)ep == cache->active_epoch && (!slot_bitmap || !((*slot_bitmap)[sl >> 3] & (1u << (sl & 7))))) {
                if (slot_bitmap) (*slot_bitmap)[sl >> 3] |= (uint8_t)(1u << (sl & 7));
                break;
            }
            ++ctr;
            if (ctr >= max_tries) throw std::runtime_error("EpochExhausted: max_tries reached");
        } else {
            break;
        }
    }

    Bytes sig;
    sig.reserve(sh.sig_bytes());
    sig.insert(sig.end(), R.begin(), R.end());

    // 4q+3b FORS (k=16, a=11 locked: 4 bottom 4-ary levels + 3 top binary levels = 256 B/tree)
    Node16 fors_roots[16];
    constexpr size_t n_fl = 2048u;
    for (int i = 0; i < 16; ++i) {
        std::vector<Node16> secs(n_fl), leaves(n_fl);
        for (size_t pair = 0; pair < n_fl / 2; ++pair) {
            Key32 q = thash_block_raw32(sk_tree, nullptr, 0, t_fors_prf(J, (uint64_t)i, (uint64_t)pair));
            memcpy(secs[2 * pair].data(), q.data(), 16);
            memcpy(secs[2 * pair + 1].data(), q.data() + 16, 16);
        }
        for (size_t g = 0; g < n_fl; ++g)
            leaves[g] = thash_block16(P, secs[g].data(), 16, t_fors_leaf(J, (uint64_t)i, (uint64_t)g));
        std::vector<std::vector<Node16>> lvls;
        lvls.push_back(std::move(leaves));
        for (int h = 1; h <= 4; ++h) {
            const auto& prev = lvls.back();
            std::vector<Node16> nxt(prev.size() / 4);
            for (size_t u = 0; u < nxt.size(); ++u) {
                uint8_t blk[64];
                for (int c = 0; c < 4; ++c) memcpy(blk + 16 * c, prev[4 * u + c].data(), 16);
                nxt[u] = thash_block16(P, blk, 64, t_fors_node(J, (uint64_t)i, h, (uint64_t)u));
            }
            lvls.push_back(std::move(nxt));
        }
        for (int h = 5; h <= 7; ++h) {
            const auto& prev = lvls.back();
            std::vector<Node16> nxt(prev.size() / 2);
            for (size_t u = 0; u < nxt.size(); ++u) {
                uint8_t blk[32];
                memcpy(blk, prev[2 * u].data(), 16);
                memcpy(blk + 16, prev[2 * u + 1].data(), 16);
                nxt[u] = thash_block16(P, blk, 32, t_fors_node(J, (uint64_t)i, h, (uint64_t)u));
            }
            lvls.push_back(std::move(nxt));
        }
        if (lvls.back().size() != 1) throw std::runtime_error("FORS tree build failed");
        fors_roots[i] = lvls.back()[0];
        sig.insert(sig.end(), secs[fidx[i]].begin(), secs[fidx[i]].end());
        uint64_t cur_idx = fidx[i];
        for (int h = 1; h <= 4; ++h) {
            const auto& prev = lvls[h - 1];
            uint64_t base = cur_idx & ~3ULL;
            int pos = (int)(cur_idx & 3ULL);
            for (int c = 0; c < 4; ++c) {
                if (c != pos) sig.insert(sig.end(), prev[base + c].begin(), prev[base + c].end());
            }
            cur_idx >>= 2;
        }
        for (int h = 5; h <= 7; ++h) {
            const auto& prev = lvls[h - 1];
            const auto& sib = prev[cur_idx ^ 1ULL];
            sig.insert(sig.end(), sib.begin(), sib.end());
            cur_idx >>= 1;
        }
    }
    Node16 cur = quad_fold16(P, fors_roots, J);

    // Hypertree
    uint64_t rem = J;
    for (int l = 0; l < sh.d(); ++l) {
        int hl = sh.heights[l];
        uint64_t leaf = rem & ((1ULL << hl) - 1), tree = rem >> hl, pos = (tree << hl) | leaf;
        if (l == sh.d() - 1 && cache && !cache->top_levels.empty()) {
            int h_min = cache->h_min;
            Bytes wsig, ap;
            if (h_min == 0) {
                wsig = wots_sign(sk_tree, P, cur, (uint64_t)l, pos);
                ap = auth_path(cache->top_levels, leaf);
                Node16 chk = verify_ht_path(P, cache->top_levels[0][leaf], ap.data(), (uint64_t)l, 0, hl, leaf, 0);
                if (!ct_eq16(chk.data(), root.data()))
                    throw std::runtime_error("C3 top-tree path integrity failure");
            } else {
                uint64_t sub_start = (leaf >> h_min) << h_min;
                size_t sub_n = 1ULL << h_min;
                std::vector<Node16> sub_leaves(sub_n);
                for (size_t i = 0; i < sub_n; ++i) {
                    uint64_t idx = sub_start + i;
                    if (idx == leaf) {
                        auto p = wots_sign_capture(sk_tree, P, cur, (uint64_t)l, idx);
                        sub_leaves[i] = p.first; wsig = std::move(p.second);
                    } else {
                        sub_leaves[i] = wots_pk(sk_tree, P, (uint64_t)l, idx);
                    }
                }
                auto sub_lvls = build_merkle(std::move(sub_leaves), [&](int h, uint64_t u, const Node16& a, const Node16& b) {
                    uint64_t u_base = (leaf >> h_min) << (h_min - h);
                    uint8_t blk[32]; memcpy(blk, a.data(), 16); memcpy(blk + 16, b.data(), 16);
                    return thash_block16(P, blk, 32, t_ht_node((uint64_t)l, 0, hl, h, u_base + u));
                });
                const Node16& c2_node = sub_lvls.back()[0];
                if (!ct_eq16(c2_node.data(), cache->top_levels[h_min][leaf >> h_min].data()))
                    throw std::runtime_error("C2 pruned subtree mismatch");
                ap = auth_path(sub_lvls, leaf & ((1ULL << h_min) - 1));
                Bytes high_ap;
                for (int hh = h_min; hh < hl; ++hh) {
                    const auto& sib = cache->top_levels[hh][(leaf >> hh) ^ 1ULL];
                    high_ap.insert(high_ap.end(), sib.begin(), sib.end());
                }
                Node16 chk = verify_ht_path(P, c2_node, high_ap.data(), (uint64_t)l, 0, hl, leaf, h_min);
                if (!ct_eq16(chk.data(), root.data()))
                    throw std::runtime_error("C3 top-tree path integrity failure");
                ap.insert(ap.end(), high_ap.begin(), high_ap.end());
            }
            sig.insert(sig.end(), wsig.begin(), wsig.end());
            sig.insert(sig.end(), ap.begin(), ap.end());
            cur = cache->top_levels.back()[0];
        } else if (l == 0 && sh.d() == 2 && cache && cache->active_epoch == (int64_t)tree && !cache->epoch_levels.empty()) {
            Bytes wsig = wots_sign(sk_tree, P, cur, (uint64_t)l, pos);
            Bytes ap = auth_path(cache->epoch_levels, leaf);
            Node16 chk = verify_ht_path(P, cache->epoch_levels[0][leaf], ap.data(), (uint64_t)l, tree, hl, leaf, 0);
            if (!ct_eq16(chk.data(), cache->epoch_levels.back()[0].data()))
                throw std::runtime_error("C3 epoch-cache path integrity failure");
            sig.insert(sig.end(), wsig.begin(), wsig.end());
            sig.insert(sig.end(), ap.begin(), ap.end());
            cur = cache->epoch_levels.back()[0];
        } else {
            size_t nl = 1ULL << hl;
            std::vector<Node16> leaves(nl);
            Bytes wsig;
            for (size_t idx = 0; idx < nl; ++idx) {
                uint64_t pidx = (tree << hl) | idx;
                if (idx == leaf) {
                    auto p = wots_sign_capture(sk_tree, P, cur, (uint64_t)l, pidx);
                    leaves[idx] = p.first; wsig = std::move(p.second);
                } else {
                    leaves[idx] = wots_pk(sk_tree, P, (uint64_t)l, pidx);
                }
            }
            auto lvls = build_merkle(std::move(leaves), [&](int h, uint64_t u, const Node16& a, const Node16& b) {
                uint8_t blk[32]; memcpy(blk, a.data(), 16); memcpy(blk + 16, b.data(), 16);
                return thash_block16(P, blk, 32, t_ht_node((uint64_t)l, tree, hl, h, u));
            });
            sig.insert(sig.end(), wsig.begin(), wsig.end());
            Bytes ap = auth_path(lvls, leaf);
            sig.insert(sig.end(), ap.begin(), ap.end());
            cur = lvls.back()[0];
        }
        rem = tree;
    }
    if (!ct_eq16(cur.data(), root.data()) || sig.size() != sh.sig_bytes())
        throw std::runtime_error("signed root/length mismatch");
    return {std::move(sig), ctr};
}

static bool verify_core(const Bytes& vk, const Key32& X, const Bytes& sig,
                        bool allow_custom_shapes = false) {
    if (vk.size() != 52) return false;
    VKShape sh;
    if (!VKShape::unpack_bytes(vk.data() + 48, sh)) return false;
    if (!allow_custom_shapes && !sh.is_core()) return false;
    if (sig.size() != sh.sig_bytes()) return false;
    Key32 P; memcpy(P.data(), vk.data(), 32);
    Node16 root; memcpy(root.data(), vk.data() + 32, 16);
    std::array<uint32_t, 16> fidx; uint64_t J = 0;
    parse_digest(sh, X, fidx, J);

    size_t off = 32;
    Node16 fors_roots[16];
    for (int i = 0; i < 16; ++i) {
        uint64_t idx = fidx[i];
        Node16 y = thash_block16(P, sig.data() + off, 16, t_fors_leaf(J, (uint64_t)i, idx));
        off += 16;
        for (int h = 1; h <= 4; ++h) {
            int pos = (int)(idx & 3ULL);
            uint8_t blk[64];
            const uint8_t* sibs = sig.data() + off;
            int si = 0;
            for (int c = 0; c < 4; ++c) {
                if (c == pos) {
                    memcpy(blk + 16 * c, y.data(), 16);
                } else {
                    memcpy(blk + 16 * c, sibs + 16 * si, 16);
                    ++si;
                }
            }
            off += 48; idx >>= 2;
            y = thash_block16(P, blk, 64, t_fors_node(J, (uint64_t)i, h, idx));
        }
        for (int h = 5; h <= 7; ++h) {
            uint8_t blk[32];
            if (idx & 1u) { memcpy(blk, sig.data() + off, 16); memcpy(blk + 16, y.data(), 16); }
            else          { memcpy(blk, y.data(), 16); memcpy(blk + 16, sig.data() + off, 16); }
            off += 16; idx >>= 1;
            y = thash_block16(P, blk, 32, t_fors_node(J, (uint64_t)i, h, idx));
        }
        fors_roots[i] = y;
    }
    Node16 cur = quad_fold16(P, fors_roots, J);

    uint64_t rem = J;
    for (int l = 0; l < sh.d(); ++l) {
        int hl = sh.heights[l];
        uint64_t leaf = rem & ((1ULL << hl) - 1), tree = rem >> hl, pos = (tree << hl) | leaf;
        Node16 y = wots_verify_pk(P, cur, sig.data() + off, (uint64_t)l, pos);
        off += 1024;
        cur = verify_ht_path(P, y, sig.data() + off, (uint64_t)l, tree, hl, leaf, 0);
        off += (size_t)hl * 16u;
        rem = tree;
    }
    return off == sig.size() && ct_eq16(cur.data(), root.data());
}

static bool verify(const Bytes& vk, const Bytes& ctx, const Bytes& msg, const Bytes& sig,
                   bool allow_custom_shapes = false) {
    if (vk.size() != 52 || ctx.size() > 255u) return false;
    VKShape sh;
    if (!VKShape::unpack_bytes(vk.data() + 48, sh)) return false;
    if (!allow_custom_shapes && !sh.is_core()) return false;
    if (sig.size() != sh.sig_bytes()) return false;
    Key32 P; memcpy(P.data(), vk.data(), 32);
    Node16 root; memcpy(root.data(), vk.data() + 32, 16);
    auto s4 = sh.pack_bytes();

    uint8_t kmsg_in[48];
    memcpy(kmsg_in, sig.data(), 28); memcpy(kmsg_in + 28, s4.data(), 4); memcpy(kmsg_in + 32, root.data(), 16);
    Key32 k_msg = thash_block32(P, kmsg_in, 48, t_kdf(0xC, 0));
    Bytes cf = ctx_frame(ctx, msg);
    Key32 D = keyed_hash(k_msg, cf.data(), cf.size());
    uint8_t x_in[64]; memcpy(x_in, D.data(), 32); memcpy(x_in + 32, sig.data(), 32);
    Key32 X = thash_block32(P, x_in, 64, t_kdf(0x1, 0));
    return verify_core(vk, X, sig, allow_custom_shapes);
}

static std::string to_hex(const uint8_t* p, size_t n) {
    static const char* hd = "0123456789abcdef";
    std::string s; s.reserve(2 * n);
    for (size_t i = 0; i < n; ++i) { s.push_back(hd[p[i] >> 4]); s.push_back(hd[p[i] & 0xF]); }
    return s;
}

} // namespace blincs

int main() {
    using namespace blincs;
    Key32 ms;
    for (int i = 0; i < 32; ++i) ms[i] = (uint8_t)(0x2A + i);
    Key32 opt0, opt1, opt2;
    for (int i = 0; i < 32; ++i) {
        opt0[i] = (uint8_t)(0x35 + i);
        opt1[i] = (uint8_t)(0x6A + i);
        opt2[i] = (uint8_t)(0x9F + i);
    }

    // 1. Core End-to-End vectors (Vec 0: |M|=0, Vec 1: |M|=24 + ctx, Vec 2: |M|=1025)
    VKShape core{{8, 8, 14}};
    auto [vk_core, cache_core] = keygen(ms, core);
    std::cout << "CORE_VK " << to_hex(vk_core.data(), vk_core.size()) << "\n";

    struct CoreVec { const char* name; Key32 opt; Bytes ctx; Bytes msg; };
    std::string ctx1 = "blincs-kat-ctx", msg1 = "BLINCS reference vectors";
    std::vector<CoreVec> cvecs = {
        {"vec0_empty", opt0, {}, {}},
        {"vec1_ctx",   opt1, Bytes(ctx1.begin(), ctx1.end()), Bytes(msg1.begin(), msg1.end())},
        {"vec2_1025B", opt2, {}, Bytes(1025, 0xEE)},
    };
    size_t neg_ok = 0;
    const size_t neg_offs[] = {
        0, 15, 31, 32, 47, 48, 239, 240, 287, 288, 2000, 4127,
        4128, 5151, 5152, 5279, 5280, 6303, 6304, 6431, 6432, 7455, 7456, 7679
    };
    for (const auto& cv : cvecs) {
        auto [sig, ctr] = sign(ms, vk_core, core, cv.opt, cv.ctx, cv.msg, &cache_core, nullptr, 0, 0);
        if (!verify(vk_core, cv.ctx, cv.msg, sig, false)) { std::cerr << "FAIL verify " << cv.name << "\n"; return 1; }
        // 34 negative cases per Core vector (102 total)
        { Bytes bvk(vk_core.begin(), vk_core.end() - 1); if (verify(bvk, cv.ctx, cv.msg, sig, false)) return 1; ++neg_ok; }
        { Bytes bvk = vk_core; bvk.push_back(0);         if (verify(bvk, cv.ctx, cv.msg, sig, false)) return 1; ++neg_ok; }
        { Bytes bsg(sig.begin(), sig.end() - 1);         if (verify(vk_core, cv.ctx, cv.msg, bsg, false)) return 1; ++neg_ok; }
        { Bytes bsg = sig; bsg.push_back(0);             if (verify(vk_core, cv.ctx, cv.msg, bsg, false)) return 1; ++neg_ok; }
        for (size_t off : neg_offs) {
            Bytes bsg = sig; bsg[off] ^= 0x01;
            if (verify(vk_core, cv.ctx, cv.msg, bsg, false)) { std::cerr << "FAIL neg @" << off << "\n"; return 1; }
            ++neg_ok;
        }
        for (size_t voff : {size_t(0), size_t(32), size_t(48)}) {
            Bytes bvk = vk_core; bvk[voff] ^= 0x01;
            if (verify(bvk, cv.ctx, cv.msg, sig, false)) return 1;
            ++neg_ok;
        }
        { Bytes bm = cv.msg; if (bm.empty()) bm.push_back(0); else bm[0] ^= 0x01;
          if (verify(vk_core, cv.ctx, bm, sig, false)) return 1; ++neg_ok; }
        { Bytes bc = cv.ctx; bc.push_back('x');
          if (verify(vk_core, bc, cv.msg, sig, false)) return 1; ++neg_ok; }
        if (verify(vk_core, Bytes(256, 'A'), cv.msg, sig, false)) { std::cerr << "FAIL ctx256\n"; return 1; }
        ++neg_ok;
        Key32 sb3 = blake3_hash_unkeyed(sig.data(), sig.size());
        std::cout << "CORE_VEC " << cv.name << " R=" << to_hex(sig.data(), 32)
                  << " B3=" << to_hex(sb3.data(), 32) << " CTR=" << ctr << "\n";
    }
    if (neg_ok != 102) { std::cerr << "FAIL neg_ok=" << neg_ok << "\n"; return 1; }
    // Verify pruned caches h_min in {1, 5, 7} produce byte-exact Vec 0 sig + C3 aborts on corrupted sibling
    {
        auto [sig0, ctr0] = sign(ms, vk_core, core, opt0, {}, {}, &cache_core, nullptr, 0, 0);
        (void)ctr0;
        for (int hm : {1, 5, 7}) {
            SubtreeCache pc = cache_core; pc.h_min = hm;
            auto [sp, cp] = sign(ms, vk_core, core, opt0, {}, {}, &pc, nullptr, 0, 0);
            (void)cp;
            if (sp != sig0) { std::cerr << "FAIL pruned cache h_min=" << hm << "\n"; return 1; }
        }
        SubtreeCache bad = cache_core;
        bad.top_levels[13][1][0] ^= 0x01;
        bool aborted = false;
        try { (void)sign(ms, vk_core, core, opt0, {}, {}, &bad, nullptr, 0, 0); }
        catch (const std::runtime_error&) { aborted = true; }
        if (!aborted) { std::cerr << "FAIL C3 corrupted sibling\n"; return 1; }
    }
    std::cout << "CORE_NEG_AND_CACHE_OK neg=" << neg_ok << "/102\n";

    // 2. Annex A / B / C / B+C vectors
    Bytes msg_ann(msg1.begin(), msg1.end()), ctx_ann(ctx1.begin(), ctx1.end());
    struct ACase { const char* name; VKShape sh; Bytes ctx; bool full; int64_t ep; uint32_t dev; uint64_t cnt; };
    std::vector<ACase> acases = {
        {"annexA_utxo_h8",        {{8}},           {},      true,  -1, 0u,        0ULL},
        {"annexA_r1cs_7_14",      {{7, 14}},       {},      true,  -1, 0u,        0ULL},
        {"annexB_epoch_6_4",      {{6, 4}},        ctx_ann, true,   5, 0u,        0ULL},
        {"annexB_epoch_19_11",    {{19, 11}},      ctx_ann, false, 42, 0u,        0ULL},
        {"annexC_audited_core",   {{8, 8, 14}},    ctx_ann, true,  -1, 0x123456u, 7ULL},
        {"annexBC_epoch_audited", {{6, 4}},        ctx_ann, true,   5, 0x123456u, 7ULL},
        {"annexA_h40_8_8_10_14",  {{8, 8, 10, 14}},{},      true,  -1, 0u,        0ULL},
    };
    for (const auto& ac : acases) {
        auto [vk, cache] = keygen(ms, ac.sh);
        if (ac.full) {
            std::vector<uint8_t> bm;
            if (ac.ep >= 0) {
                cache.active_epoch = ac.ep;
                size_t n_slots = 1ULL << ac.sh.heights[0];
                bm.assign((n_slots + 7) / 8, 0);
            }
            auto [sig, ctr] = sign(ms, vk, ac.sh, opt1, ac.ctx, msg_ann, &cache,
                                   ac.ep >= 0 ? &bm : nullptr, ac.dev, ac.cnt);
            if (!verify(vk, ac.ctx, msg_ann, sig, true)) { std::cerr << "FAIL annex " << ac.name << "\n"; return 1; }
            if (!ac.sh.is_core() && verify(vk, ac.ctx, msg_ann, sig, false)) { std::cerr << "FAIL core policy\n"; return 1; }
            if (ac.dev != 0) {
                auto ks_a = derive_shape_keys(ms, ac.sh);
                Key32 ak = derive_audit_key(ks_a.sk_prf);
                auto [d_out, c_out] = audit_decrypt_r(ak, sig.data());
                if (d_out != ac.dev || c_out != ac.cnt) { std::cerr << "FAIL audit decrypt\n"; return 1; }
                if (classify_audit(false, 0, 0, d_out, c_out) != "firstObserved") return 1;
                if (classify_audit(true, d_out, c_out, d_out, c_out + 1) != "monotonicNext") return 1;
                if (classify_audit(true, d_out, c_out, d_out, c_out) != "localRollback") return 1;
                if (classify_audit(true, d_out, c_out, d_out, c_out + 5) != "unobservedGap") return 1;
                if (classify_audit(true, d_out, c_out, d_out + 1, 0) != "otherDevice") return 1;
                if (classify_audit(false, 0, 0, 0, 0) != "invalidDevice") return 1;
            }
            Key32 sb3 = blake3_hash_unkeyed(sig.data(), sig.size());
            std::cout << "ANNEX " << ac.name << " VK=" << to_hex(vk.data(), 52)
                      << " R=" << to_hex(sig.data(), 32) << " B3=" << to_hex(sb3.data(), 32)
                      << " CTR=" << ctr << "\n";
        } else {
            auto ks = derive_shape_keys(ms, ac.sh);
            auto s4 = ac.sh.pack_bytes();
            uint8_t meta8[8] = {0};
            Bytes cf = ctx_frame(ac.ctx, msg_ann);
            Bytes sp(8 + cf.size()); memcpy(sp.data(), meta8, 8); memcpy(sp.data() + 8, cf.data(), cf.size());
            Key32 k_in = thash_block32(ks.sk_prf, opt1.data(), 32, t_kdf(0x3, 0));
            Key32 d_salt = keyed_hash(k_in, sp.data(), sp.size());
            uint8_t oi[64]; memcpy(oi, d_salt.data(), 32); memcpy(oi + 32, opt1.data(), 32);
            Key32 out32 = thash_block32(ks.sk_prf, oi, 64, t_kdf(0x2, 0));
            uint32_t r0 = load_le32(out32.data() + 28);
            uint8_t ki[48]; memcpy(ki, out32.data(), 28); memcpy(ki + 28, s4.data(), 4); memcpy(ki + 32, vk.data() + 32, 16);
            Key32 k_msg = thash_block32(ks.P, ki, 48, t_kdf(0xC, 0));
            Key32 D = keyed_hash(k_msg, cf.data(), cf.size());
            uint32_t ctr = 0; const uint32_t max_t = 1u << (ac.sh.heights[1] + 8);
            Key32 R, X; std::array<uint32_t, 16> fidx; uint64_t J = 0;
            uint8_t xi[64]; memcpy(xi, D.data(), 32);
            while (true) {
                memcpy(R.data(), out32.data(), 28); store_le32(R.data() + 28, r0 ^ ctr);
                memcpy(xi + 32, R.data(), 32);
                X = thash_block32(ks.P, xi, 64, t_kdf(0x1, 0));
                parse_digest(ac.sh, X, fidx, J);
                if ((int64_t)(J >> 19) == ac.ep) break;
                ++ctr;
                if (ctr >= max_t) { std::cerr << "FAIL max_tries\n"; return 1; }
            }
            std::cout << "ANNEX " << ac.name << " VK=" << to_hex(vk.data(), 52)
                      << " R=" << to_hex(R.data(), 32) << " X=" << to_hex(X.data(), 32)
                      << " J=" << J << " CTR=" << ctr << "\n";
        }
    }

    // 3. Normative reject shapes must all fail unpack_bytes!
    const uint8_t bad_shapes[][4] = {
        {0x22,0x88,0x03,0x04}, {0x1c,0x00,0x00,0x00}, {0x51,0x15,0x00,0x00},
        {0x01,0x08,0x00,0x00}, {0xa4,0x00,0x00,0x00}, {0x20,0x08,0x00,0x00},
    };
    for (const auto& bs : bad_shapes) {
        VKShape tmp;
        if (VKShape::unpack_bytes(bs, tmp)) { std::cerr << "FAIL reject shape!\n"; return 1; }
    }
    std::cout << "REJECT_SHAPES_OK 6/6\n";
    return 0;
}
