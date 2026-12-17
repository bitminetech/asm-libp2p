#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_sort_score(uint32_t *, const uint64_t *, const uint64_t *);

static const uint64_t bits[] = {
    0x0000000000000000, 0x0000000000000001, 0x000fffffffffffff,
    0x0010000000000000, 0x3ff0000000000000, 0x3ff0000000000001,
    0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff8000000000001,
    0x8000000000000000, 0x8000000000000001, 0x800fffffffffffff,
    0x8010000000000000, 0xbff0000000000000, 0xbff0000000000001,
    0xffefffffffffffff, 0xfff0000000000000, 0xfff8000000000001
};
enum { N = sizeof bits / sizeof bits[0], STRIDE = 23, SCORE = 20 };

static double score(unsigned index) {
    double value;
    memcpy(&value, &bits[index], sizeof value);
    return value;
}

static void check(unsigned id, const uint32_t *input, size_t len) {
    uint64_t table[N * STRIDE], saved[N * STRIDE], count = len;
    _Alignas(8) uint32_t list[2 * N + 4], expected[2 * N + 4];
    memset(table, 0xa5, sizeof table);
    for (unsigned i = 0; i < N; i++) table[i * STRIDE + SCORE] = bits[i];
    memcpy(saved, table, sizeof table);
    memset(list, 0x5a, sizeof list);
    memcpy(list + 2, input, len * sizeof *input);
    memcpy(expected, list, sizeof list);
    for (size_t i = 3; i <= len + 1; i++) {
        uint32_t x = expected[i];
        size_t j = i;
        while (j > 2 && !(score(expected[j - 1]) >= score(x))) {
            expected[j] = expected[j - 1];
            j--;
        }
        expected[j] = x;
    }
    if (test_sort_score(list + 2, &count, table) != 0 || count != len ||
        memcmp(table, saved, sizeof table) || memcmp(list, expected, sizeof list)) {
        fprintf(stderr, "SortScore case %u failed\n", id);
        exit(1);
    }
}

int main(void) {
    uint32_t all[2 * N];
    unsigned n = 0;
    for (unsigned i = 0; i < N; i++) {
        all[i] = i;
        all[2 * N - 1 - i] = i;
    }
    check(++n, all, 0);
    check(++n, all, 1);
    check(++n, all, N);
    check(++n, all + N, N);
    check(++n, all, 2 * N);
    for (unsigned i = 0; i < N; i++)
        for (unsigned j = 0; j < N; j++)
            for (unsigned k = 0; k < N; k++)
                check(++n, (uint32_t[]){i, j, k}, 3);
    printf("SortScore %u cases passed\n", n);
    return 0;
}
