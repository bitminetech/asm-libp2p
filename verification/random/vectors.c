#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_random(void *, void *);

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
        for (unsigned order = 0; order < 2; ++order) {
            uint64_t words[13], count;
            unsigned char *arena = (unsigned char *)words, copy[sizeof words];
            unsigned off = order ? 56 : 8;
            unsigned char *block = arena + off, *drbg = arena + (order ? 8 : 48);
            memset(arena, order ? 0x5a : 0xa5, sizeof words);
            for (unsigned i = 0; i < 40; ++i) drbg[i] = octet(c, i);
            memcpy(copy, arena, sizeof words);
            memcpy(&count, drbg + 32, 8);
            ++count;
            memcpy(copy + (drbg - arena) + 32, &count, 8);
            if (test_random(drbg, block)) return 2;
            if (memcmp(copy, arena, off) ||
                memcmp(copy + off + 32, block + 32, sizeof words - off - 32)) return 3;
            for (unsigned i = 0; i < 32; ++i) {
                if (hex[block[i] >> 4] != expected[c][2*i] ||
                    hex[block[i] & 15] != expected[c][2*i + 1]) {
                    fprintf(stderr, "random case %u order %u byte %u\n", c, order, i);
                    return 4;
                }
            }
        }
    }
    printf("PASS random %u calls\n", 2 * n);
    return 0;
}
