#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_random_below(void *, void *);

static const char *const expected[] = {
#include "digest.inc"
};

static unsigned char octet(unsigned c, unsigned i) {
    if (c == 0) return 0;
    if (c == 1) return 255;
    if (c == 2) return (unsigned char)i;
    if (c == 3) return (unsigned char)(255 - i);
    if (c < 324) return (i == (c - 4) / 8) ? (unsigned char)(1u << ((c - 4) % 8)) : 0;
    return (unsigned char)((c - 324) * (2*i + 1) + 13*i*i + 101*i);
}

int main(void) {
    static const char hex[] = "0123456789abcdef";
    unsigned n = sizeof(expected) / sizeof(*expected);
    if (n != 580) return 1;
    for (unsigned c = 0; c < n; ++c) {
        uint64_t x = 0;
        for (unsigned i = 0; i < 16; ++i) {
            const char *digit = strchr(hex, expected[c][i]);
            if (!digit || !*digit) return 2;
            x |= (uint64_t)(digit - hex) << (8 * (i / 2) + (i % 2 ? 0 : 4));
        }
        uint64_t high = UINT64_C(1) << 63;
        uint64_t bounds[] = {1, 2, 3, 7, 8, 9, 255, 256, 257, UINT32_MAX,
                             high - 1, high, high + 1, UINT64_MAX, x ? x : 1,
                             x == UINT64_MAX ? 1 : x + 1};
        for (unsigned j = 0; j < 16; ++j) {
            for (unsigned order = 0; order < 2; ++order) {
                uint64_t words[8], count, result = x % bounds[j];
                unsigned char *arena = (unsigned char *)words, copy[sizeof words];
                unsigned char *sel = arena + (order ? 48 : 8), *drbg = arena + (order ? 8 : 16);
                memset(arena, order ? 0x5a : 0xa5, sizeof words);
                for (unsigned i = 0; i < 40; ++i) drbg[i] = octet(c, i);
                memcpy(sel, &bounds[j], 8);
                memcpy(copy, arena, sizeof words);
                memcpy(&count, drbg + 32, 8);
                ++count;
                memcpy(copy + (drbg - arena) + 32, &count, 8);
                memcpy(copy + (sel - arena), &result, 8);
                if (test_random_below(drbg, sel)) return 3;
                if (memcmp(copy, arena, sizeof words)) {
                    fprintf(stderr, "random_below seed %u bound %u order %u\n", c, j, order);
                    return 4;
                }
            }
        }
    }
    printf("PASS random_below %u calls\n", 32 * n);
    return 0;
}
