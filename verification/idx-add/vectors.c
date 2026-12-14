#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_idx_add(uint32_t *, const uint64_t *);

static unsigned cases;

static int check(uint32_t *actual, uint32_t *expected, size_t n, uint64_t hash,
                 size_t skip, uint64_t entry) {
    uint64_t request[] = {n, hash, entry};
    size_t first = hash % n;
    for (size_t i = 0; i < n + 2; ++i)
        expected[i] = 0x80000001u + (uint32_t)i;
    expected[1 + (first + skip) % n] = 0;
    if (skip + 1 < n)
        expected[1 + (first + skip + 1) % n] = 0;
    memcpy(actual, expected, (n + 2) * sizeof *actual);
    size_t cursor = first;
    while (expected[cursor + 1]) cursor = (cursor + 1) % n;
    expected[cursor + 1] = (uint32_t)entry + 1;
    uint64_t status = test_idx_add(actual + 1, request);
    ++cases;
    return !status && !memcmp(actual, expected, (n + 2) * sizeof *actual) &&
        request[0] == n && request[1] == hash && request[2] == entry;
}

int main(void) {
    const size_t maximum = 33554432;
    uint32_t *actual = malloc((maximum + 2) * sizeof *actual);
    uint32_t *expected = malloc((maximum + 2) * sizeof *expected);
    if (!actual || !expected) return 1;
    for (size_t n = 1; n <= 64; ++n) {
        const uint64_t hashes[] = {0, n - 1, n, n + 1, UINT64_C(1) << 63, UINT64_MAX};
        for (unsigned h = 0; h < sizeof hashes / sizeof hashes[0]; ++h)
            for (size_t skip = 0; skip < n; ++skip)
                if (!check(actual, expected, n, hashes[h], skip, skip % 2 ? 0xffffff : 0))
                    return 1;
    }
    if (!check(actual, expected, maximum, UINT64_MAX, maximum - 1, 0xffffff)) return 1;
    free(actual);
    free(expected);
    printf("Index insertion passed %u cases\n", cases);
    return 0;
}
