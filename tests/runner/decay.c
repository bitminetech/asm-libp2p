#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_libp2p_decay(uint64_t *counter, const uint64_t *factor, const uint64_t *threshold);

struct decay_vector {
    uint64_t counter;
    uint64_t factor;
    uint64_t threshold;
    uint64_t expected;
};

static const struct decay_vector vectors[] = {
    /* Signed zeros, snapping, equality, and the adjacent thresholds. */
    {0x8000000000000000, 0x3fe0000000000000, 0, 0x8000000000000000},
    {0x8000000000000000, 0x3fe0000000000000, 1, 0},
    {0xc000000000000000, 0x3fe0000000000000, 0x3ff0000000000000, 0xbff0000000000000},
    {0xc000000000000000, 0x3fe0000000000000, 0x3ff0000000000001, 0},
    {0xc000000000000000, 0x3fe0000000000000, 0x3fefffffffffffff, 0xbff0000000000000},
    {0xc000000000000000, 0x3fe0000000000000, 0xbff0000000000000, 0xbff0000000000000},
    {0x3ff0000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000},
    /* Half of one subnormal ULP ties down, half of three ties up. */
    {1, 0x3fe0000000000000, 0, 0},
    {3, 0x3fe0000000000000, 0, 2},
    {0x8000000000000001, 0x3fe0000000000000, 0, 0x8000000000000000},
    {0x0010000000000000, 0x3fe0000000000000, 0, 0x0008000000000000},
    {0x0010000000000000, 0x3fefffffffffffff, 0, 0x0010000000000000},
    {0x3ff0000000000000, 1, 1, 1},
    {0x3ff0000000000000, 1, 2, 0},
    /* Normal inexact product, overflow, infinity and unordered threshold. */
    {0x3ff0000000000001, 0x3ff0000000000001, 0, 0x3ff0000000000002},
    {0x7fefffffffffffff, 0x4000000000000000, 0, 0x7ff0000000000000},
    {0xfff0000000000000, 0x3ff0000000000000, 0x7ff0000000000000, 0xfff0000000000000},
    {0x3ff0000000000000, 0x3ff0000000000000, 0x7ff8123456789abc, 0x3ff0000000000000},
};

static int check(struct decay_vector v) {
    uint64_t state[] = {0x12345678, v.counter, 0x87654321};
    uint64_t factor = v.factor;
    uint64_t threshold = v.threshold;
    uint64_t status = test_libp2p_decay(&state[1], &factor, &threshold);
    if (status || state[0] != 0x12345678 || state[1] != v.expected || state[2] != 0x87654321 ||
        factor != v.factor || threshold != v.threshold) {
        fprintf(stderr, "decay %016" PRIx64 " * %016" PRIx64 ", threshold %016" PRIx64
                ": expected %016" PRIx64 ", got %016" PRIx64 ", status %" PRIu64 "\n",
                v.counter, v.factor, v.threshold, v.expected, state[1], status);
        return 0;
    }
    return 1;
}

#if defined(__riscv)
static uint64_t random_word(uint64_t *seed) {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    return *seed;
}

static int compare_fp(uint64_t counter, uint64_t factor, uint64_t threshold, unsigned initial_flags) {
    uint64_t product, below;
    unsigned expected_flags, observed_flags;
    __asm__ volatile (
        "csrw fflags, %[initial]\n"
        "fmv.d.x ft0, %[counter]\n"
        "fmv.d.x ft1, %[factor]\n"
        "fmv.d.x ft2, %[threshold]\n"
        "fmul.d ft0, ft0, ft1\n"
        "fabs.d ft1, ft0\n"
        "flt.d %[below], ft1, ft2\n"
        "fmv.x.d %[product], ft0\n"
        "csrr %[flags], fflags"
        : [below] "=&r"(below), [product] "=r"(product), [flags] "=r"(expected_flags)
        : [counter] "r"(counter), [factor] "r"(factor), [threshold] "r"(threshold), [initial] "r"(initial_flags)
        : "ft0", "ft1", "ft2");
    __asm__ volatile ("csrw fflags, %0" :: "r"(initial_flags));
    int ok = check((struct decay_vector){counter, factor, threshold, below ? 0 : product});
    __asm__ volatile ("csrr %0, fflags" : "=r"(observed_flags));
    if (expected_flags != observed_flags) {
        fprintf(stderr, "fflags %016" PRIx64 " * %016" PRIx64 ": expected %u, got %u\n",
                counter, factor, expected_flags, observed_flags);
        return 0;
    }
    return ok;
}
#endif

int main(void) {
    for (unsigned i = 0; i < sizeof vectors / sizeof vectors[0]; ++i)
        if (!check(vectors[i]))
            return 1;
    printf("Decay direct vectors: %zu passed\n", sizeof vectors / sizeof vectors[0]);

#if defined(__riscv)
    static const uint64_t special[] = {
        0, 0x8000000000000000, 1, 3, 0x000fffffffffffff, 0x0010000000000000,
        0x3fefffffffffffff, 0x3fe0000000000000, 0x3ff0000000000000, 0x7fefffffffffffff,
        0x7ff0000000000000, 0xfff0000000000000, 0x7ff8123456789abc, 0xfff0123456789abc,
    };
    const unsigned count = sizeof special / sizeof special[0];
    for (unsigned i = 0; i < count; ++i)
        for (unsigned j = 0; j < count; ++j)
            for (unsigned k = 0; k < count; ++k)
                if (!compare_fp(special[i], special[j], special[k], (i + j + k) & 31))
                    return 1;
    uint64_t seed = 0xa054dd74c8fe4912;
    for (unsigned i = 0; i < 100000; ++i) {
        uint64_t counter = random_word(&seed);
        uint64_t factor = random_word(&seed);
        uint64_t threshold = random_word(&seed);
        if (!compare_fp(counter, factor, threshold, i & 31))
            return 1;
    }
    puts("Decay RISC-V instruction differential: 102744 passed");
#endif
    return 0;
}
