#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif

extern uint64_t CORE test_libp2p_id_less(const unsigned char *, const uint64_t *,
                                       const unsigned char *, const uint64_t *, uint64_t *);

static unsigned tested;

static int check(const unsigned char *a, uint64_t alen, const unsigned char *b, uint64_t blen,
                 uint64_t expected)
{
    uint64_t result[3] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};
    unsigned char saved_a[48], saved_b[48];
    memcpy(saved_a, a, sizeof saved_a);
    memcpy(saved_b, b, sizeof saved_b);
    const uint64_t status = test_libp2p_id_less(a, &alen, b, &blen, result + 1);
    ++tested;
    if (status || result[1] != expected || result[0] != UINT64_MAX || result[2] != UINT64_MAX
        || memcmp(saved_a, a, sizeof saved_a) || memcmp(saved_b, b, sizeof saved_b)) {
        fprintf(stderr, "IdLess vector %u failed at lengths %llu and %llu\n", tested,
                (unsigned long long)alen, (unsigned long long)blen);
        return 1;
    }
    return 0;
}

int main(void)
{
    _Alignas(8) unsigned char a[48], b[48];
    memset(a, 0xff, sizeof a);
    memset(b, 0xff, sizeof b);
    for (uint64_t alen = 0; alen <= sizeof a; ++alen) {
        for (uint64_t blen = 0; blen <= sizeof b; ++blen) {
            if (check(a, alen, b, blen, alen < blen))
                return 1;
        }
        if (check(a, alen, a, alen, 0))
            return 1;
    }
    for (unsigned pos = 0; pos < sizeof a; ++pos) {
        for (unsigned byte = 0; byte < 256; ++byte) {
            a[pos] = (unsigned char)byte;
            b[pos] = 0x80;
            if (check(a, sizeof a, b, sizeof b, byte < 0x80)
                || check(b, sizeof b, a, sizeof a, byte > 0x80))
                return 1;
        }
        a[pos] = 0xff;
        b[pos] = 0xff;
    }
    printf("IdLess direct vectors: %u comparisons passed\n", tested);
    return 0;
}
