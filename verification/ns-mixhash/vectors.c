#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_ns_mixhash(void *, void *);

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
    static const unsigned large[] = {511,512,513,1023,1024,1025,4095,4096,16384,65535,65536};
    if (n != 1040) return 1;
    for (unsigned c = 0; c < n; ++c) {
        unsigned bytes = c < 772 ? 32 : c < 1029 ? c - 772 : large[c - 1029];
        for (unsigned order = 0; order < 2; ++order) {
            static uint64_t words[8210];
            static unsigned char copy[sizeof words];
            unsigned char *arena = (unsigned char *)words;
            unsigned off = order ? 65608 : 8;
            unsigned char *key = arena + off, *p = arena + (order ? 8 : 48);
            uint64_t header[3] = {65592,24,32 + bytes};
            memset(arena, order ? 0xa5 : 0x5a, sizeof words);
            memcpy(p, header, sizeof header);
            for (unsigned i = 0; i < 32; ++i) key[i] = octet(c, i);
            for (unsigned i = 0; i < bytes; ++i) p[56+i] = octet(c, i + 32);
            memcpy(copy, arena, sizeof words);
            memcpy(copy + (p - arena) + 24, key, 32);
            if (test_ns_mixhash(p, key)) return 2;
            if (memcmp(copy, arena, off) ||
                memcmp(copy + off + 32, key + 32, sizeof words - off - 32)) return 3;
            for (unsigned i = 0; i < 32; ++i) {
                if (hex[key[i] >> 4] != expected[c][2*i] ||
                    hex[key[i] & 15] != expected[c][2*i + 1]) {
                    fprintf(stderr, "ns_mixhash case %u order %u byte %u\n", c, order, i);
                    return 4;
                }
            }
        }
    }
    printf("PASS ns_mixhash %u calls\n", 2 * n);
    return 0;
}
