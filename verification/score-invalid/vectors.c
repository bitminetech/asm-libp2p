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
extern CALL uint64_t test_score_invalid(uint64_t *state, const uint64_t *request);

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
static void test(uint64_t initial, unsigned peer, unsigned topic, unsigned mode, unsigned sticky) {
    uint64_t state[528], expected[528], request[] = {peer, topic, 1};
    const unsigned row = 2048 / 8 + topic * 57;
    const unsigned cell = 3424 / 8 + (peer * 3 + topic) * 8 + 6;
    memset(state, 0xa5, sizeof(state));
    state[920 / 8] = mode == 0 ? 0 : UINT64_MAX;
    state[1344 / 8] = 2048;
    state[1352 / 8] = 3;
    state[1360 / 8] = 3424;
    state[row] = mode == 1 ? 0 : UINT64_C(1) << 63;
    state[row + 1] = mode == 2 ? ~UINT64_C(2) : mode == 3 ? 2 : UINT64_MAX;
    state[cell] = initial;
    memcpy(expected, state, sizeof(state));
    unsigned flags = sticky;
    if (mode >= 3) {
        double counter;
        memcpy(&counter, &initial, sizeof(counter));
        volatile double old = counter;
        set_flags(sticky);
        double sum = old + 1.0;
        memcpy(&expected[cell], &sum, sizeof(sum));
        flags = get_flags();
    }
    set_flags(sticky);
    uint64_t status = test_score_invalid(state, request);
    unsigned actual_flags = get_flags();
    if (status || request[0] != peer || request[1] != topic || request[2] != 1 ||
        memcmp(state, expected, sizeof(state)) || actual_flags != flags) {
        fprintf(stderr, "P4 mode=%u peer=%u topic=%u counter=%016" PRIx64
                " result=%016" PRIx64 "/%016" PRIx64 " flags=%x/%x\n",
                mode, peer, topic, initial, state[cell], expected[cell], actual_flags, flags);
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
    for (unsigned i = 0; i < sizeof(counters) / sizeof(counters[0]); ++i) {
        for (unsigned p = 0; p < 4; ++p)
            for (unsigned t = 0; t < 3; ++t)
                for (unsigned m = 0; m < 5; ++m) {
                    test(counters[i], p, t, m, 0);
                    test(counters[i], p, t, m, max_flags);
                }
    }
    uint64_t seed = UINT64_C(0x65c580dabc879534);
    for (unsigned i = 0; i < 40000; ++i) {
        uint64_t counter = next(&seed);
        test(counter, i % 4, i % 3, i % 5, (unsigned)next(&seed) & max_flags);
    }
    printf("score-invalid: %u binary64 result and sticky exception vectors passed\n", cases);
    return 0;
}
