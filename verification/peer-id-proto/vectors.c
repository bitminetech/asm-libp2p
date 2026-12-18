#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_peer_id_proto(const void *, void *);

static const char *const expected[] = {
#include "digest.inc"
};

static unsigned char octet(unsigned p, unsigned i) {
    unsigned options[] = {0, 255, i, 255-i, 1u << (i%8), 13*i*i+101*i+3, (i%2) ? 255 : 0, 127*i+19};
    return (unsigned char)options[p];
}

int main(void) {
    static const char digits[] = "0123456789abcdef";
    if (sizeof expected / sizeof *expected != 1032) return 1;
    for (unsigned c = 0; c < 1032; ++c) {
        unsigned n = c / 8, len = n <= 42 ? n+2 : 34;
        if (strlen(expected[c]) != 2*len) return 2;
        for (unsigned order = 0; order < 2; ++order) {
            uint64_t words[29], header[] = {152,24,n};
            unsigned char *base = (unsigned char *)words, before[sizeof words];
            unsigned off = order ? 8 : 168;
            unsigned char *src = base + (order ? 72 : 8), *id = base + off;
            memset(base, order ? 0x5a : 0xa5, sizeof words);
            memcpy(src, header, sizeof header);
            for (unsigned i = 0; i < n; ++i) src[24+i] = octet(c%8,i);
            memcpy(before, base, sizeof before);
            if (test_peer_id_proto(src, id)) return 3;
            if (memcmp(base,before,off) ||
                memcmp(id+56,before+off+56,sizeof words-off-56)) return 4;
            for (unsigned i = 0; i < 6; ++i) if (id[i]) return 5;
            for (unsigned i = 0; i < len; ++i) {
                if (digits[id[6+i] >> 4] != expected[c][2*i] ||
                    digits[id[6+i] & 15] != expected[c][2*i+1]) {
                    fprintf(stderr, "peer ID mismatch at case %u, order %u, byte %u\n", c,order,i);
                    return 6;
                }
            }
        }
    }
    puts("PASS peer_id_proto 2064 calls");
    return 0;
}
