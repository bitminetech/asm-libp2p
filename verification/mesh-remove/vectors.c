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
extern CALL uint64_t test_mesh_remove(uint64_t *cell, uint64_t *topic,
    const uint64_t *now, const uint64_t *scoring);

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
static uint64_t digest = UINT64_C(14695981039346656037);

static uint64_t oracle(uint64_t delivered, uint64_t limit, uint64_t failure) {
    double a, b, total;
    memcpy(&a, &delivered, 8);
    memcpy(&b, &limit, 8);
    memcpy(&total, &failure, 8);
#if defined(__x86_64__)
    __asm__ volatile (
        "ucomisd %1, %0\n\tjbe 1f\n\tsubsd %1, %0\n\tmulsd %0, %0\n\t"
        "addsd %2, %0\n\tmovsd %0, %2\n1:"
        : "+&x"(b), "+x"(a), "+x"(total) : : "cc", "memory");
#elif defined(__aarch64__)
    __asm__ volatile (
        "fcmp %d1, %d0\n\tb.pl 1f\n\tfsub %d0, %d0, %d1\n\t"
        "fmul %d0, %d0, %d0\n\tfadd %d2, %d0, %d2\n1:"
        : "+&w"(b), "+w"(a), "+w"(total) : : "cc", "memory");
#elif defined(__riscv)
    unsigned long less;
    __asm__ volatile (
        "flt.d %0, %2, %1\n\tbeqz %0, 1f\n\tfsub.d %1, %1, %2, rne\n\t"
        "fmul.d %1, %1, %1, rne\n\tfadd.d %3, %1, %3, rne\n1:"
        : "=&r"(less), "+&f"(b), "+f"(a), "+f"(total) : : "memory");
#endif
    memcpy(&failure, &total, 8);
    return failure;
}

static int run(uint64_t a, uint64_t b, uint64_t old, unsigned gate) {
    uint64_t cell[10], topic[59], ctx[4], want[10], stable[59], args[4];
    memset(cell, 0xa5, sizeof cell);
    memset(topic, 0x5a, sizeof topic);
    memset(ctx, 0x3c, sizeof ctx);
    cell[1] = old | 2;
    cell[2] = gate == 6 ? UINT64_MAX : 9;
    cell[5] = a;
    cell[6] = old;
    topic[1] = gate == 2 ? 0 : UINT64_MAX;
    topic[2] = gate == 3 ? 1 : 3;
    topic[37] = gate == 4 ? 1 : b | 1;
    topic[50] = b;
    topic[52] = 10;
    ctx[1] = gate == 5 ? 19 : 20;
    ctx[2] = (gate == 1 || gate == 4) ? 0 : 2;
    memcpy(want, cell, sizeof want);
    memcpy(stable, topic, sizeof stable);
    memcpy(args, ctx, sizeof args);
    unsigned before = cases++ % 32;
    set_flags(before);
    if (!gate || gate == 6) want[6] = oracle(a,b,old);
    want[1] &= ~UINT64_C(2);
    --stable[37];
    digest = (digest ^ want[6]) * UINT64_C(1099511628211);
    unsigned expected = get_flags();
    set_flags(before);
    uint64_t status = test_mesh_remove(cell+1, topic+1, ctx+1, ctx+2);
    unsigned actual = get_flags();
    if (status || actual != expected || memcmp(want, cell, sizeof cell) ||
        memcmp(stable, topic, sizeof topic) || memcmp(args, ctx, sizeof args)) {
        fprintf(stderr, "mesh removal %u gate %u %016" PRIx64 " %016" PRIx64 " %016" PRIx64
            " got %016" PRIx64 "/%x want %016" PRIx64 "/%x\n",
            cases, gate, a,b,old,cell[6],actual,want[6],expected);
        return 1;
    }
    return 0;
}

static uint64_t next_word(uint64_t *seed) {
    *seed = *seed * UINT64_C(6364136223846793005) + 1442695040888963407ULL;
    return *seed;
}

int main(void) {
    static const uint64_t words[] = {
        0, 1, 2, 3, 0xfffffffffffff, 0x10000000000000, 0x10000000000001,
        0x1e60000000000000, 0x1ff0000000000000, 0x3fefffffffffffff,
        0x3ff0000000000000, 0x3ff0000000000001, 0x4000000000000000,
        0x5ff0000000000000, 0x7fefffffffffffff, 0x7ff0000000000000,
        0x7ff0000000000001, 0x7ff8000000000001
    };
    uint64_t seed = 78;
    const unsigned n = sizeof words/sizeof words[0];
    for (unsigned j=0; j<7; ++j)
        if (run(0,words[10],words[10],j)) return 1;
    for (unsigned i=0; i<2*n; ++i)
        for (unsigned j=0; j<2*n; ++j)
            for (unsigned k=0; k<2*n; ++k)
                if (run(words[i/2] | ((uint64_t)(i%2)<<63),
                        words[j/2] | ((uint64_t)(j%2)<<63),
                        words[k/2] | ((uint64_t)(k%2)<<63),0)) return 1;
    for (unsigned j=0; j<100000; ++j) {
        uint64_t a=next_word(&seed), b=next_word(&seed), old=next_word(&seed);
        if (run(a,b,old,0)) return 1;
    }
    printf("PASS mesh removal %u cases %016" PRIx64 "\n",cases,digest);
    return 0;
}
