// Independent clean-room C++17 reference & KAT generator for locked BLINCS-128 vNext
// (`blincs-128-vnext-2026-12-22-final`: locked a=11, mandatory 4q+3b FORS, zero extra wire options).
// Cross-checked byte-for-byte against `blincs_vnext_ref.py` & stock `b3sum`.
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <sstream>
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

static Key32 thash_block_raw32(const Key32& key, const uint8_t* data, size_t len, uint64_t tweak) {
    assert(len <= 64 && tweak < (1ULL << 58));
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
    assert(len <= 64);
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

// Self-describing 4-byte VK shape header (a = 11 locked, 4q+3b FORS mandatory)
struct VKShape {
    std::vector<int> heights;
    int d() const { return (int)heights.size(); }
    int H() const { int s = 0; for (int h : heights) s += h; return s; }
    uint32_t pack_u32() const {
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
    size_t sig_bytes() const { return 4128u + 16u * ((size_t)d() * 64u + (size_t)H()); }
};

static uint64_t comb_u64(uint64_t x, uint64_t m) {
    if (m > x) return 0;
    uint64_t mp = std::min(m, x - m), res = 1;
    for (uint64_t i = 1; i <= mp; ++i) res = (res * (x - mp + i)) / i;
    return res;
}
static std::vector<int> unrank_comb(int n, int k, uint64_t r) {
    int top = n - 1;
    std::vector<int> out(k);
    for (int j = k - 1; j >= 0; --j) {
        uint64_t m = (uint64_t)(j + 1), x = (uint64_t)top;
        uint64_t c = comb_u64(x, m);
        while (c > r) { c = (c * (x - m)) / x; --x; }
        out[j] = (int)x; r -= c; top = (int)x - 1;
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
    int active_epoch = -1;
    std::vector<std::vector<Node16>> epoch_levels;
};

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
    return {std::move(vk), SubtreeCache{std::move(lvls), -1, {}}};
}

static std::pair<Bytes, uint32_t> sign(
    const Key32& master_seed, const Bytes& vk, const VKShape& sh,
    const Key32& opt_rand, const Bytes& ctx, const Bytes& msg,
    SubtreeCache* cache, std::vector<uint8_t>* slot_bitmap,
    uint32_t device_id, uint64_t count
) {
    auto ks = derive_shape_keys(master_seed, sh);
    const Key32& P = ks.P;
    const Key32& sk_tree = ks.sk_tree;
    const Key32& sk_prf = ks.sk_prf;
    assert(memcmp(vk.data(), P.data(), 32) == 0);
    Node16 root; memcpy(root.data(), vk.data() + 32, 16);
    auto s4 = sh.pack_bytes();

    uint8_t meta8[8] = {0};
    if (device_id != 0) {
        assert(device_id < (1u << 24) && count < ((1ULL << 40) - 1));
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
        if (cache && cache->active_epoch >= 0 && sh.d() == 2) {
            int h0 = sh.heights[0];
            uint64_t ep = J >> h0, sl = J & ((1ULL << h0) - 1);
            if ((int)ep == cache->active_epoch && (!slot_bitmap || !((*slot_bitmap)[sl >> 3] & (1u << (sl & 7))))) {
                if (slot_bitmap) (*slot_bitmap)[sl >> 3] |= (uint8_t)(1u << (sl & 7));
                break;
            }
            ++ctr;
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
        assert(lvls.back().size() == 1);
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
            auto [wpk, wsig] = wots_sign_capture(sk_tree, P, cur, (uint64_t)l, pos);
            assert(wpk == cache->top_levels[0][leaf]);
            sig.insert(sig.end(), wsig.begin(), wsig.end());
            Bytes ap = auth_path(cache->top_levels, leaf);
            sig.insert(sig.end(), ap.begin(), ap.end());
            cur = cache->top_levels.back()[0];
        } else if (l == 0 && sh.d() == 2 && cache && cache->active_epoch == (int)tree && !cache->epoch_levels.empty()) {
            auto [wpk, wsig] = wots_sign_capture(sk_tree, P, cur, (uint64_t)l, pos);
            assert(wpk == cache->epoch_levels[0][leaf]);
            sig.insert(sig.end(), wsig.begin(), wsig.end());
            Bytes ap = auth_path(cache->epoch_levels, leaf);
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
    assert(cur == root && sig.size() == sh.sig_bytes());
    return {std::move(sig), ctr};
}

static bool verify(const Bytes& vk, const VKShape& sh, const Bytes& ctx, const Bytes& msg, const Bytes& sig) {
    if (vk.size() != 52 || sig.size() != sh.sig_bytes()) return false;
    Key32 P; memcpy(P.data(), vk.data(), 32);
    Node16 root; memcpy(root.data(), vk.data() + 32, 16);
    auto s4 = sh.pack_bytes();
    if (memcmp(vk.data() + 48, s4.data(), 4) != 0) return false;

    uint8_t kmsg_in[48];
    memcpy(kmsg_in, sig.data(), 28); memcpy(kmsg_in + 28, s4.data(), 4); memcpy(kmsg_in + 32, root.data(), 16);
    Key32 k_msg = thash_block32(P, kmsg_in, 48, t_kdf(0xC, 0));
    Bytes cf = ctx_frame(ctx, msg);
    Key32 D = keyed_hash(k_msg, cf.data(), cf.size());
    uint8_t x_in[64]; memcpy(x_in, D.data(), 32); memcpy(x_in + 32, sig.data(), 32);
    Key32 X = thash_block32(P, x_in, 64, t_kdf(0x1, 0));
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
        uint64_t idx = leaf;
        for (int h = 1; h <= hl; ++h) {
            uint8_t blk[32];
            if (idx & 1u) { memcpy(blk, sig.data() + off, 16); memcpy(blk + 16, y.data(), 16); }
            else          { memcpy(blk, y.data(), 16); memcpy(blk + 16, sig.data() + off, 16); }
            off += 16; idx >>= 1;
            y = thash_block16(P, blk, 32, t_ht_node((uint64_t)l, tree, hl, h, idx));
        }
        cur = y; rem = tree;
    }
    return off == sig.size() && cur == root;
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
    Key32 master_seed, opt_rand;
    for (int i = 0; i < 32; ++i) { master_seed[i] = (uint8_t)i; opt_rand[i] = (uint8_t)(0xA0 + i); }
    uint8_t mix_in[64], mix_out[64];
    for (int i = 0; i < 64; ++i) mix_in[i] = (uint8_t)i;
    mix64_star(mix_in, mix_out);

    std::string msg_s = "hello locked zero-Double BLINCS vNext";
    Bytes msg(msg_s.begin(), msg_s.end());

    struct Case { const char* name; VKShape sh; std::string ctx_s; bool full_sign; int active_epoch; uint32_t dev_id; uint64_t cnt; };
    std::vector<Case> cases = {
        {"default-blincs128-core",       {{8, 8, 14}},         "",                    true,  -1, 0u,        0ULL},
        {"annexA-utxo-d1-h8",            {{8}},                "",                    true,  -1, 0u,        0ULL},
        {"annexA-r1cs-crosslink-d2-7-14",{{7, 14}},            "",                    true,  -1, 0u,        0ULL},
        {"annexB-epoch-d2-6-4",          {{6, 4}},             "blincs-vnext-kat-v1", true,   5, 0u,        0ULL},
        {"annexB-epoch-d2-19-11",        {{19, 11}},           "blincs-vnext-kat-v1", false, 42, 0u,        0ULL},
        {"annexC-audited-d3-8-8-14",     {{8, 8, 14}},         "blincs-vnext-kat-v1", true,  -1, 0x123456u, 7ULL},
        {"annexA-h40-d4-8-8-10-14",      {{8, 8, 10, 14}},     "",                    true,  -1, 0u,        0ULL},
    };

    std::cout << "{\n  \"suite\": \"blincs-128-vnext-2026-12-22-final\",\n";
    std::cout << "  \"fors\": \"4q+3b (k=16, a=11 locked; 4 bottom 4-ary + 3 top binary = 256 B/tree)\",\n";
    std::cout << "  \"master_seed32\": \"" << to_hex(master_seed.data(), 32) << "\",\n";
    std::cout << "  \"opt_rand32\": \"" << to_hex(opt_rand.data(), 32) << "\",\n";
    std::cout << "  \"msg_ascii\": \"" << msg_s << "\",\n";
    std::cout << "  \"mix64_star_kat\": {\"in64\": \"" << to_hex(mix_in, 64) << "\", \"out64\": \"" << to_hex(mix_out, 64) << "\"},\n";
    std::cout << "  \"vectors\": [\n";

    for (size_t ci = 0; ci < cases.size(); ++ci) {
        auto& c = cases[ci];
        Bytes ctx(c.ctx_s.begin(), c.ctx_s.end());
        auto ks = derive_shape_keys(master_seed, c.sh);
        auto [vk, cache] = keygen(master_seed, c.sh);
        auto s4 = c.sh.pack_bytes();

        std::cout << "    {\n";
        std::cout << "      \"name\": \"" << c.name << "\",\n";
        std::cout << "      \"heights\": [";
        for (size_t i = 0; i < c.sh.heights.size(); ++i) std::cout << (i ? "," : "") << c.sh.heights[i];
        std::cout << "], \"a\": 11, \"H\": " << c.sh.H() << ", \"sig_bytes\": " << c.sh.sig_bytes() << ",\n";
        std::cout << "      \"ctx_ascii\": \"" << c.ctx_s << "\", \"shape4_hex\": \"" << to_hex(s4.data(), 4) << "\",\n";
        std::cout << "      \"vk_hex\": \"" << to_hex(vk.data(), vk.size()) << "\"";

        if (c.dev_id != 0) {
            Key32 ak = thash_block32(ks.sk_prf, nullptr, 0, t_kdf(0xE, 2));
            std::cout << ",\n      \"ak_hex\": \"" << to_hex(ak.data(), 32) << "\", \"device_id\": " << c.dev_id << ", \"count\": " << c.cnt;
        }

        if (c.full_sign) {
            std::vector<uint8_t> bm;
            if (c.active_epoch >= 0) {
                cache.active_epoch = c.active_epoch;
                bm.assign((1ULL << c.sh.heights[0]) / 8, 0);
            }
            auto [sig, ctr] = sign(master_seed, vk, c.sh, opt_rand, ctx, msg, &cache,
                                   c.active_epoch >= 0 ? &bm : nullptr, c.dev_id, c.cnt);
            bool ok = verify(vk, c.sh, ctx, msg, sig);
            assert(ok);
            Key32 sig_b3 = keyed_hash(ks.P, sig.data(), sig.size());
            std::cout << ",\n      \"grind_ctr\": " << ctr;
            if (c.active_epoch >= 0) std::cout << ", \"active_epoch\": " << c.active_epoch;
            std::cout << ",\n      \"R_hex\": \"" << to_hex(sig.data(), 32) << "\",\n";
            std::cout << "      \"sig_b3_under_P\": \"" << to_hex(sig_b3.data(), 32) << "\",\n";
            std::cout << "      \"verify_ok\": true\n";
        } else {
            uint8_t meta8[8] = {0};
            Bytes cf = ctx_frame(ctx, msg);
            Bytes sp(8 + cf.size()); memcpy(sp.data(), meta8, 8); memcpy(sp.data() + 8, cf.data(), cf.size());
            Key32 k_in = thash_block32(ks.sk_prf, opt_rand.data(), 32, t_kdf(0x3, 0));
            Key32 d_salt = keyed_hash(k_in, sp.data(), sp.size());
            uint8_t oi[64]; memcpy(oi, d_salt.data(), 32); memcpy(oi + 32, opt_rand.data(), 32);
            Key32 out32 = thash_block32(ks.sk_prf, oi, 64, t_kdf(0x2, 0));
            uint32_t r0 = load_le32(out32.data() + 28);
            uint8_t r_msg[28]; memcpy(r_msg, out32.data(), 28);
            uint8_t ki[48]; memcpy(ki, r_msg, 28); memcpy(ki + 28, s4.data(), 4); memcpy(ki + 32, vk.data() + 32, 16);
            Key32 k_msg = thash_block32(ks.P, ki, 48, t_kdf(0xC, 0));
            Key32 D = keyed_hash(k_msg, cf.data(), cf.size());
            uint32_t ctr = 0; Key32 R, X; std::array<uint32_t, 16> fidx; uint64_t J = 0;
            uint8_t xi[64]; memcpy(xi, D.data(), 32);
            while (true) {
                memcpy(R.data(), r_msg, 28); store_le32(R.data() + 28, r0 ^ ctr);
                memcpy(xi + 32, R.data(), 32);
                X = thash_block32(ks.P, xi, 64, t_kdf(0x1, 0));
                parse_digest(c.sh, X, fidx, J);
                if ((int)(J >> 19) == c.active_epoch) break;
                ++ctr;
            }
            std::cout << ",\n      \"active_epoch\": " << c.active_epoch << ", \"grind_ctr\": " << ctr << ",\n";
            std::cout << "      \"R_hex\": \"" << to_hex(R.data(), 32) << "\",\n";
            std::cout << "      \"X_hex\": \"" << to_hex(X.data(), 32) << "\",\n";
            std::cout << "      \"J\": " << J << "\n";
        }
        std::cout << "    }" << (ci + 1 < cases.size() ? "," : "") << "\n";
    }
    std::cout << "  ]\n}\n";
    return 0;
}
