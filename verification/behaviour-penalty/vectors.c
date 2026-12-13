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
extern CALL uint64_t test_behaviour_penalty(uint64_t *counter, const uint64_t *count);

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
static void test(uint64_t initial, uint64_t count, unsigned sticky) {
    uint64_t words[] = {UINT64_C(0xbaadcafebabeface), initial, UINT64_C(0xbeefcabcabeddcab)};
    uint64_t input = count;
    volatile uint64_t integer = count;
    double counter;
    memcpy(&counter, &initial, sizeof(counter));
    volatile double old = counter;

    set_flags(sticky);
    volatile double converted = (double)integer;
    double sum = old + converted;
    uint64_t expected;
    memcpy(&expected, &sum, sizeof(expected));
    unsigned expected_flags = get_flags();

    set_flags(sticky);
    uint64_t status = test_behaviour_penalty(words + 1, &input);
    unsigned actual_flags = get_flags();
    if (status || input != count || words[1] != expected || actual_flags != expected_flags ||
        words[0] != UINT64_C(0xbaadcafebabeface) || words[2] != UINT64_C(0xbeefcabcabeddcab)) {
        fprintf(stderr, "P7 counter=%016" PRIx64 " count=%016" PRIx64 " result=%016" PRIx64
                "/%016" PRIx64 " flags=%x/%x\n",
                initial, count, words[1], expected, actual_flags, expected_flags);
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
        test(counters[i], 0, 0);
        test(counters[i], 1, max_flags);
        for (unsigned bit = 0; bit < 64; ++bit) {
            uint64_t power = UINT64_C(1) << bit;
            for (int nearby = -8; nearby <= 8; ++nearby) {
                test(counters[i], power + nearby, 0);
                test(counters[i], UINT64_MAX - power + nearby, max_flags);
            }
        }
    }
    uint64_t seed = UINT64_C(0x65c580dabc879534);
    for (unsigned i = 0; i < 40000; ++i) {
        uint64_t counter = next(&seed), count = next(&seed);
        test(counter, count, (unsigned)next(&seed) & max_flags);
    }
    printf("behaviour-penalty: %u binary64 result and sticky exception vectors passed\n", cases);
    return 0;
}
