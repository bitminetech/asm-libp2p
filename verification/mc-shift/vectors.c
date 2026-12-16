#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_mc_shift(void *);
enum { CAP = 64, ROWS = 2048, HEAP = 16384, SIZE = HEAP + 65536 };
static uint64_t runs;

static uint64_t digest(const uint8_t *p) {
    uint64_t n;
    memcpy(&n, p, 8);
    uint64_t h = UINT64_C(14695981039346656037);
    for (size_t j = 0; j < n; ++j)
        h = (h ^ p[8+j]) * UINT64_C(1099511628211);
    return h;
}

static void insert(uint32_t *cells, size_t n, size_t home, uint32_t value) {
    size_t i = home;
    while (cells[i]) i = (i + 1) % n;
    cells[i] = value;
}

static int check(unsigned seed, size_t cap, size_t stride, size_t length, size_t used,
                 int collide, size_t target) {
    const size_t n = 2 * cap;
    const size_t head = (target + used) % cap;
    const size_t oldest = (head + cap - used) % cap;
    const size_t index = ROWS + cap*stride;
    const size_t victim = ROWS + oldest*stride;
    const size_t pos = (seed & 1) * 64;
    const int merge = seed % 5;
    const uint64_t payload = seed % 7 ? HEAP + pos + 16 : 0;
    const uint64_t mark = UINT64_C(1) << 32;
    const size_t expired = used ? seed % (used+1) : 0;
    const uint64_t ttl = 5, now = 100;
    static _Alignas(8) unsigned char actual[SIZE+16], expected[SIZE+16];
    memset(actual, 0xac, sizeof actual);
    uint64_t *state = (uint64_t *)(actual+8);
    uint8_t *entries = (uint8_t *)state + ROWS;
    uint32_t *cells = (uint32_t *)((uint8_t *)state + index);
    size_t home[CAP];
    memset(cells, 0, n * 4);
    state[1392/8] = ROWS;
    state[1400/8] = cap;
    state[1408/8] = index;
    state[1416/8] = stride;
    state[1544/8] = head;
    state[1552/8] = used;
    state[1464/8] = HEAP;
    state[1472/8] = 65536;
    state[1976/8] = merge ? 65472 : 65536;
    for (size_t j = 0; j < 48; ++j) state[1592/8+j] = UINT64_MAX;
    uint64_t *buddy = state + (HEAP + (pos^64))/8;
    for (size_t j = 0; j < 65536; j += 64) state[(HEAP+j)/8] = 6;
    buddy[0] = 6;
    if (merge) {
        buddy[0] += mark;
        buddy[1] = buddy[2] = UINT64_MAX;
        state[1592/8+6] = pos^64;
    }
    state[808/8] = ttl;
    state[1568/8] = now;
    for (size_t k = 0; k < used; ++k) {
        size_t row = ROWS + ((target + k) % cap)*stride;
        state[(row+48)/8] = k ? 0 : payload;
        state[(row+64)/8] = k < expired ? (seed % 5 ? now-ttl : UINT64_MAX) : now-ttl+1;
        state[(row+72)/8] = 1;
    }
    state[(victim+72)/8] = !!used;
    uint64_t rnd = seed + 1;
    for (size_t j = 0; j < cap; ++j) {
        uint8_t *p = entries + j*stride;
        uint64_t len = collide ? length : (length + j * 13) % 33;
        memcpy(p, &len, 8);
        for (size_t k = 0; k < len; ++k) {
            rnd = rnd * UINT64_C(6364136223846793005) + 1;
            p[8+k] = (uint8_t)(rnd >> 56);
        }
        if (collide && len) {
            /* Generate the same home at the last slot without assuming equal IDs. */
            for (unsigned b = 0; b < 256; ++b) {
                p[7+len] = (uint8_t)b;
                if (digest(p) % n == n-1) break;
            }
        }
        home[j] = digest(p) % n;
        if ((j + cap - target) % cap < used) insert(cells,n,home[j],(uint32_t)j + 1);
    }
    memcpy(expected, actual, sizeof expected);
    /* Independently rebuild the suffix in probe order, including wraparound. */
    uint64_t *out = (uint64_t *)(expected+8);
    uint32_t *ref = (uint32_t *)((uint8_t *)out + index);
    for (size_t k = 0; k < expired; ++k) {
        size_t slot = (target+k) % cap;
        size_t i = home[slot];
        while (ref[i] && ref[i] != slot + 1) i = (i+1) % n;
        if (!ref[i]) return 0;
        ref[i] = 0;
        for (i = (i+1) % n; ref[i]; i = (i+1) % n) {
            uint32_t v = ref[i];
            ref[i] = 0;
            insert(ref,n,home[v-1],v);
        }
        out[(ROWS+slot*stride+72)/8] = 0;
    }
    if (expired) {
        out[1552/8] = used-expired;
        if (payload) {
            out[1976/8] -= 64;
            const size_t level = merge ? 7 : 6;
            const size_t base = merge ? 0 : pos;
            if (merge) {
                out[(HEAP+(pos^64))/8] = 6;
                out[1592/8+6] = UINT64_MAX;
            }
            out[(HEAP+base)/8] = mark+level;
            out[(HEAP+base)/8+1] = out[(HEAP+base)/8+2] = UINT64_MAX;
            out[1592/8+level] = base;
        }
    }
    uint64_t status = test_mc_shift(state);
    ++runs;
    if (status || memcmp(actual,expected,sizeof actual)) return 0;
    for (size_t k = expired; k < used; ++k) {
        size_t j = (target + k) % cap;
        size_t i = home[j];
        while (cells[i] && cells[i] != j+1) i = (i+1) % n;
        if (!cells[i]) return 0;
    }
    return 1;
}

int main(void) {
    for (unsigned seed = 0; seed < 660; ++seed) {
        size_t cap = seed < 528 ? (size_t)1 << (seed % 7) : 1 + seed % 64;
        for (unsigned collide = 0; collide < 2; ++collide)
            for (size_t j = 0; j < cap; ++j)
                if (!check(seed,cap,88+8*(seed%6),seed%33,
                           seed % 3 ? cap : seed % cap,collide,j)) {
                    fprintf(stderr,"mc-shift failure seed=%u cap=%zu collide=%u target=%zu\n",
                            seed, cap, collide, j);
                    return 1;
                }
    }
    printf("mc-shift: %llu cases passed\n",(unsigned long long)runs);
    return 0;
}
