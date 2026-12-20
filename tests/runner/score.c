#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif
extern uint64_t CORE test_score(const uint64_t *, const uint64_t *,
                                const uint64_t *, uint64_t *);

#define ONE UINT64_C(0x3ff0000000000000)
#define HALF UINT64_C(0x3fe0000000000000)
#define TWO UINT64_C(0x4000000000000000)
#define NEG UINT64_C(0xbff0000000000000)
#define PUT(off,value) state[(off) / 8] = (value)

static const uint64_t values[] = {
    0, 0x8000000000000000, ONE, TWO, HALF, NEG, 1, 0x0010000000000000,
    0x3ff0000000000001, 0x3fefffffffffffff, 0x7fefffffffffffff,
    0x7ff0000000000000, 0xfff0000000000000, 0x7ff800000000002a, 0x7ff000000000002b
};
static const uint64_t times[] = {
    0, 1, 10, 11, 17, 0x1fffffffffffff, 0x20000000000001,
    0x7fffffffffffffff, 0x8000000000000000, 0x8000000000000401, UINT64_MAX
};

static uint64_t state[640], saved[640];
enum { PEERS = 2048, TOPICS = 3072, ROWS = 4096, PEER = PEERS + 184 };

static void init(unsigned m, uint64_t x) {
    unsigned count = m == 1 ? 0 : m % 3 == 0 ? 1 : 2;
    memset(state, 0xa5, sizeof state);
    PUT(0, sizeof state);
    PUT(920, m != 0);
    PUT(992, m == 24 ? x : HALF);
    PUT(1000, m == 27 ? x : NEG);
    PUT(1008, m == 25 ? 2 : m == 26 ? 3 : 1);
    PUT(1016, m == 30 ? x : NEG);
    PUT(1024, m == 29 ? x : ONE);
    PUT(1040, m == 21 ? x : m == 22 ? TWO : 0);
    PUT(1328, PEERS);
    PUT(1336, 5);
    PUT(1344, TOPICS);
    PUT(1352, count);
    PUT(1360, ROWS);
    for (unsigned i = 0; i < 5; ++i) {
        unsigned off = PEERS + i * 184;
        PUT(off, (i == 2 ? UINT64_C(2) : UINT64_C(1)) << 32);
        PUT(off + 96, 7);
        PUT(off + 104, i == 4 ? 10 : 9);
        PUT(off + 112, i == 3 ? 6 : 4);
    }
    PUT(PEER + 120, m == 23 ? x : ONE);
    PUT(PEER + 128, m == 28 ? x : TWO);
    unsigned t = TOPICS, r = ROWS + count * 64;
    PUT(t, m != 2);
    PUT(t + 8, m == 3 ? 1 : 3);
    PUT(t + 320, m == 4 ? x : HALF);
    PUT(t + 328, m == 5 ? x : ONE);
    PUT(t + 336, m == 6 ? 0 : m == 7 ? 3 : 1);
    PUT(t + 344, m == 8 ? x : m == 9 ? TWO : UINT64_C(0x43f0000000000000));
    PUT(t + 352, m == 10 ? x : HALF);
    PUT(t + 376, m == 11 ? x : NEG);
    PUT(t + 392, m == 12 ? x : TWO);
    PUT(t + 408, 10);
    PUT(t + 424, m == 13 ? x : NEG);
    PUT(t + 440, m == 14 ? x : NEG);
    PUT(r, m == 15 ? 1 : 3);
    PUT(r + 8, m == 16 ? 12 : 0);
    PUT(r + 24, m == 17 ? x : ONE);
    PUT(r + 32, m == 18 ? x : HALF);
    PUT(r + 40, m == 19 ? x : ONE);
    PUT(r + 48, m == 20 ? x : HALF);
    t += 456;
    r += 64;
    PUT(t, 1);
    PUT(t + 8, 2);
    PUT(t + 320, ONE);
    PUT(t + 328, ONE);
    PUT(t + 336, 10);
    PUT(t + 344, TWO);
    PUT(t + 352, HALF);
    PUT(t + 376, NEG);
    PUT(t + 392, ONE);
    PUT(t + 408, 10);
    PUT(t + 424, NEG);
    PUT(t + 440, NEG);
    PUT(r, 0);
    PUT(r + 8, 0);
    PUT(r + 24, TWO);
    PUT(r + 32, ONE);
    PUT(r + 40, HALF);
    PUT(r + 48, 0);
}

int main(void) {
    uint64_t h = UINT64_C(14695981039346656037);
    for (unsigned m = 0; m < 31; ++m)
        for (unsigned i = 0; i < sizeof times / sizeof *times; ++i)
            for (unsigned j = 0; j < sizeof values / sizeof *values; ++j) {
                init(m, values[j]);
                memcpy(saved, state, sizeof state);
                uint64_t now = times[i], out[] = {17, ~values[j], 29};
                uint64_t status = test_score(state, state + PEER/8, &now, out + 1);
                if (status || out[0] != 17 || out[2] != 29 || times[i] != now ||
                    memcmp(saved, state, sizeof state)) return 1;
                h = (h ^ out[1]) * UINT64_C(1099511628211);
            }
#if defined(__riscv)
    const uint64_t expected = UINT64_C(10238758007024747482);
#else
    const uint64_t expected = UINT64_C(11355793616107520487);
#endif
    if (h != expected) {
        fprintf(stderr, "score digest %" PRIu64 ", expected %" PRIu64 "\n", h, expected);
        return 1;
    }
    puts("PASS score 5115 cases");
    return 0;
}
