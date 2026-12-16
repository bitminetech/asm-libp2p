#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_seen_expire(uint32_t *, uint64_t *, const uint8_t *, uint64_t *);
enum { CAP = 64, WIDTH = 160 };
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
    const uint64_t now = seed % 5 ? 100 : UINT64_MAX - 1;
    const uint64_t ttl = seed % 7 ? 12 : 0;
    const size_t drop = seed % 4 == 0 ? 0 : seed % 4 == 1 ? used : used / 2;
    uint64_t count[3] = {0xfaceface,used,0x24681357};
    uint64_t request[7] = {n, UINT64_MAX, stride, head, cap, now, ttl}, saved[7];
    _Alignas(8) uint8_t entries[CAP*WIDTH], original[CAP*WIDTH];
    _Alignas(8) uint32_t actual[2*CAP+4], expected[2*CAP+4];
    uint32_t *cells = actual + 2;
    size_t home[CAP];
    memset(actual, 0xb7, sizeof actual);
    memset(cells, 0, n * 4);
    memset(entries, 0xac, sizeof entries);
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
        size_t age = (j + cap - target) % cap;
        /* A later stale row must survive the first fresh row. */
        uint64_t stamp = now - ttl + (age == drop);
        if (age < drop && seed % 3 == 0 && ttl) stamp = UINT64_MAX;
        memcpy(p+40, &stamp, 8);
        home[j] = digest(p) % n;
        if ((j + cap - target) % cap < used) insert(cells,n,home[j],(uint32_t)j + 1);
    }
    memcpy(saved, request, sizeof request);
    memcpy(original, entries, sizeof entries);
    memcpy(expected, actual, sizeof expected);
    /* Independently rebuild the suffix in probe order, including wraparound. */
    uint32_t *ref = expected + 2;
    size_t i;
    for (size_t k = 0; k < drop; ++k) {
        size_t victim = (target + k) % cap;
        saved[1] = victim;
        i = home[victim];
        while (ref[i] && ref[i] != victim + 1) i = (i+1) % n;
        if (!ref[i]) return 0;
        ref[i] = 0;
        for (i = (i+1) % n; ref[i]; i = (i+1) % n) {
            uint32_t v = ref[i];
            ref[i] = 0;
            insert(ref,n,home[v-1],v);
        }
    }
    uint64_t status = test_seen_expire(cells,request,entries,count+1);
    ++runs;
    if (status || count[1] != used-drop || count[0] != 0xfaceface ||
        count[2] != 0x24681357 || memcmp(actual,expected,sizeof actual) ||
        memcmp(original,entries,sizeof entries) || memcmp(request,saved,sizeof saved)) return 0;
    for (size_t k = drop; k < used; ++k) {
        size_t j = (target + k) % cap;
        i = home[j];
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
                if (!check(seed,cap,96,seed%33,
                           seed % 3 ? cap : seed % cap,collide,j)) {
                    fprintf(stderr,"seen-expire failure seed=%u cap=%zu collide=%u target=%zu\n",
                            seed, cap, collide, j);
                    return 1;
                }
    }
    printf("seen-expire: %llu cases passed\n",(unsigned long long)runs);
    return 0;
}
