#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_reseed(const void *, void *);

static const char *const expected[] = {
#include "digest.inc"
};

static unsigned char octet(unsigned c, unsigned i) {
    if (c == 0) return 0;
    if (c == 1) return 255;
    if (c == 2) return (unsigned char)i;
    if (c == 3) return (unsigned char)(255 - i);
    if (c < 516) return (i == (c - 4) / 8) ? (unsigned char)(1u << ((c - 4) % 8)) : 0;
    return (unsigned char)((c - 516) * (2*i + 1) + 13*i*i + 101*i);
}

int main(void) {
    static const char hex[] = "0123456789abcdef";
    unsigned n = sizeof(expected) / sizeof(*expected);
    if (n != 772) return 1;
    for (unsigned c = 0; c < n; ++c) {
        for (unsigned order = 0; order < 2; ++order) {
            uint64_t words[13];
            unsigned char *arena = (unsigned char *)words, copy[sizeof(words)];
            unsigned off = order ? 56 : 8;
            unsigned char *key = arena + off, *entropy = arena + 64 - off;
            memset(arena, 0x5a, sizeof words);
            for (unsigned i = 0; i < 32; ++i) {
                key[i] = octet(c, i);
                entropy[i] = octet(c, i + 32);
            }
            memcpy(copy, arena, sizeof words);
            if (test_reseed(entropy, key)) return 2;
            if (memcmp(copy, arena, off) ||
                memcmp(copy + off + 32, key + 32, sizeof words - off - 32)) return 3;
            for (unsigned i = 0; i < 32; ++i) {
                if (hex[key[i] >> 4] != expected[c][2*i] ||
                    hex[key[i] & 15] != expected[c][2*i + 1]) {
                    fprintf(stderr, "reseed case %u order %u byte %u\n", c, order, i);
                    return 4;
                }
            }
        }
    }
    printf("PASS reseed %u calls\n", 2 * n);
    return 0;
}
