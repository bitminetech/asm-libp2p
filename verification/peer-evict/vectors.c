#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_peer_evict(const uint64_t *, void *, void *, uint64_t *);

enum { SLOT = 23, LIMIT = 65535 };
static uint64_t peers[LIMIT * SLOT + 2], rows[LIMIT * 8 + 2];
static uint64_t saved_peers[LIMIT * SLOT + 2], saved_rows[LIMIT * 8 + 2];

static int check(unsigned count, unsigned mode, unsigned topics) {
    const unsigned width = topics * 8;
    uint64_t shape[] = {width, count}, out[] = {11, 0xdeadbeef, 13};
    const size_t pbytes = (count * SLOT + 2) * sizeof(uint64_t);
    const size_t rbytes = (count * width + 2) * sizeof(uint64_t);
    memset(peers, 0x5a, pbytes);
    memset(rows, 0xc3, rbytes);
    uint64_t answer = 0, least = UINT64_MAX;
    for (unsigned i = 0; i < count; ++i) {
        unsigned kind = mode % 6;
        uint32_t state = kind == 0 ? UINT32_MAX : kind <= 2 ? 2 : (i + mode) % 5;
        uint64_t expiry = kind == 1 ? UINT64_MAX : kind == 2 ? 0 :
            ((uint64_t)((mode + i) % 2) << 63) + (mode * 17 + i * 3) % 13;
        uint64_t *p = peers + 1 + i * SLOT;
        memcpy((unsigned char *)p + 4, &state, 4);
        p[19] = expiry;
        if (state == 2 && (!answer || expiry < least)) {
            answer = i + 1;
            least = expiry;
        }
    }
    memcpy(saved_peers, peers, pbytes);
    memcpy(saved_rows, rows, rbytes);
    if (answer) {
        memset((unsigned char *)(saved_peers + 1 + (answer - 1) * SLOT) + 4, 0, 4);
        memset(saved_rows + 1 + (answer - 1) * width, 0, width * sizeof(uint64_t));
    }
    if (test_peer_evict(shape, rows + 1, peers + 1, out + 1) || out[1] != answer ||
        shape[0] != width || shape[1] != count || out[0] != 11 || out[2] != 13 ||
        memcmp(saved_peers, peers, pbytes) || memcmp(saved_rows, rows, rbytes)) {
        fprintf(stderr, "peer eviction mismatch %u %u %u\n", count, mode, topics);
        return 1;
    }
    return 0;
}

int main(void) {
    unsigned cases = 0;
    for (unsigned n = 0; n <= 64; ++n) {
        for (unsigned mode = 0; mode < 96; ++mode) {
            if (check(n, mode, mode % 11 + 1)) return 1;
            ++cases;
        }
    }
    if (check(1, 1, 4096) || check(LIMIT, 95, 1)) return 1;
    printf("peer eviction passed %u cases\n", cases + 2);
    return 0;
}
