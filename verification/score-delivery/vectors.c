#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#pragma STDC FENV_ACCESS ON

#if defined(__x86_64__)
#define CALL __attribute__((sysv_abi))
#else
#define CALL
#endif
extern CALL uint64_t test_score_delivery(uint64_t *state, const uint64_t *request);

static void set_flags(unsigned flags) {
#if defined(__x86_64__)
    unsigned control = 0x1f80 | flags;
    __asm__ volatile("ldmxcsr %0" : : "m"(control) : "memory");
#elif defined(__aarch64__)
    uint64_t status = flags, control = 0;
    __asm__ volatile("msr fpcr, %0\n\tmsr fpsr, %1" : : "r"(control), "r"(status) : "memory");
#elif defined(__riscv)
    __asm__ volatile("csrw fcsr, %0" : : "r"((uint64_t)flags) : "memory");
#endif
}

static unsigned get_flags(void) {
#if defined(__x86_64__)
    unsigned status;
    __asm__ volatile("stmxcsr %0" : "=m"(status) : : "memory");
    return status & 0x3f;
#elif defined(__aarch64__)
    uint64_t status;
    __asm__ volatile("mrs %0, fpsr" : "=r"(status) : : "memory");
    return (unsigned)status & 0x9f;
#elif defined(__riscv)
    uint64_t status;
    __asm__ volatile("csrr %0, fflags" : "=r"(status) : : "memory");
    return (unsigned)status;
#endif
}

static unsigned cases;
static uint64_t increment(uint64_t initial, uint64_t cap) {
    const uint64_t infinity = UINT64_C(0x7ff0000000000000);
    const uint64_t quiet = UINT64_C(0x0008000000000000);
    double x, y;
    memcpy(&x, &initial, sizeof(x));
    memcpy(&y, &cap, sizeof(y));
    volatile double old = x;
    double updated = old + 1.0;
    uint64_t bits;
    memcpy(&bits, &updated, sizeof(bits));
    volatile double operand = y;
    volatile int equal = updated == operand;
    int a_nan = (bits & INT64_MAX) > infinity;
    int b_nan = (cap & INT64_MAX) > infinity;
    if (a_nan || b_nan) {
#if defined(__riscv)
        (void)quiet;
        return UINT64_C(0x7ff8000000000000);
#elif defined(__aarch64__)
        if (b_nan && !(cap & quiet)) return cap | quiet;
#endif
        return a_nan ? bits : cap | quiet;
    }
    if (equal) return bits | cap;
    return updated < y ? bits : cap;
}

static void test(uint64_t initial, uint64_t cap, unsigned peer, unsigned topic, unsigned mode,
                 unsigned sticky, unsigned pair) {
    uint64_t state[528], expected[528], request[3] = {peer, topic, pair & 1}, original[3];
    const unsigned row = 2048 / 8 + topic * 57;
    const unsigned cell = 3424 / 8 + (peer * 3 + topic) * 8;
    memset(state, 0xa5, sizeof(state));
    state[920 / 8] = mode == 0 ? 0 : UINT64_MAX;
    state[1344 / 8] = 2048;
    state[1352 / 8] = 3;
    state[1360 / 8] = 3424;
    state[row] = mode == 1 ? 0 : UINT64_C(1) << 63;
    state[row + 1] = mode == 2 ? ~UINT64_C(2) : mode == 3 ? 2 : UINT64_MAX;
    state[row + 46] = cap;
    state[row + 50] = initial;
    state[cell] = ~UINT64_C(2) | (pair & 2);
    state[cell + 3] = initial;
    state[cell + 4] = cap;
    memcpy(expected, state, sizeof(state));
    memcpy(original, request, sizeof(request));
    set_flags(sticky);
    if (mode >= 3 && (pair & 1)) expected[cell + 3] = increment(initial, cap);
    if (mode >= 3 && (pair & 2)) expected[cell + 4] = increment(cap, initial);
    unsigned flags = get_flags();
    set_flags(sticky);
    uint64_t status = test_score_delivery(state, request);
    unsigned actual_flags = get_flags();
    if (status || memcmp(request, original, sizeof(original)) ||
        memcmp(state, expected, sizeof(state)) || actual_flags != flags) {
        fprintf(stderr, "score-delivery mode=%u pair=%u peer=%u topic=%u counter=%016" PRIx64
                " cap=%016" PRIx64 " flags=%x/%x first=%016" PRIx64 "/%016" PRIx64
                " mesh=%016" PRIx64 "/%016" PRIx64 "\n", mode, pair, peer, topic,
                initial, cap, actual_flags, flags, state[cell + 3], expected[cell + 3],
                state[cell + 4], expected[cell + 4]);
        exit(1);
    }
    ++cases;
}

static uint64_t next(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return *state = x;
}

int main(void) {
    const uint64_t counters[] = {
        0, UINT64_C(0x8000000000000000), 1, UINT64_C(0x8000000000000001),
        UINT64_C(0x000fffffffffffff), UINT64_C(0x0010000000000000),
        UINT64_C(0x3fefffffffffffff), UINT64_C(0xbfefffffffffffff),
        UINT64_C(0x3ff0000000000000), UINT64_C(0xbff0000000000000),
        UINT64_C(0xc340000000000000), UINT64_C(0x43e0000000000000),
        UINT64_C(0xc3e0000000000000), UINT64_C(0xc3efffffffffffff),
        UINT64_C(0x7fefffffffffffff), UINT64_C(0xffefffffffffffff),
        UINT64_C(0x7ff0000000000000), UINT64_C(0xfff0000000000000),
        UINT64_C(0x7ff0000000000003), UINT64_C(0xfff0000000000100),
        UINT64_C(0x7ff8000000000003), UINT64_C(0xfff8000000000100),
    };
    const unsigned max_flags =
#if defined(__x86_64__)
        0x3f;
#elif defined(__aarch64__)
        0x9f;
#else
        0x1f;
#endif
    const unsigned n = sizeof(counters) / sizeof(counters[0]);
    for (unsigned i = 0; i < n; ++i)
        for (unsigned j = 0; j < n; ++j)
            for (unsigned pair = 0; pair < 4; ++pair)
                for (unsigned m = 0; m < 5; ++m) {
                    test(counters[i], counters[j], i % 4, j % 3, m, 0, pair);
                    test(counters[i], counters[j], i % 4, j % 3, m, max_flags, pair);
                }
    uint64_t seed = UINT64_C(0x65c580dabc879534);
    for (unsigned i = 0; i < 40000; ++i) {
        uint64_t counter = next(&seed);
        uint64_t cap = next(&seed);
        test(counter, cap, (i / 4) % 4, i % 3, i % 5, (unsigned)next(&seed) & max_flags, i % 4);
    }
    printf("score-delivery: %u cases passed\n", cases);
    return 0;
}
