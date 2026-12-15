#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_peer_release(const uint64_t *, void *, void *);
static uint64_t rows[32770], want[32770];

int main(void) {
    unsigned cases = 0;
    for (unsigned n = 1; n <= 4096; ++n) {
        uint64_t count = 8*n;
        uint64_t peer[25], before[25];
        memset(peer, (int)(0x37 + n), sizeof peer);
        peer[1] = ((uint64_t)(1 + (n & 1)) << 32) | (uint32_t)(n * 0x9e3779b9U);
        memcpy(before, peer, sizeof peer);
        before[1] &= UINT32_MAX;
        memset(rows, 1 + (n % 255), (count + 2) * sizeof *rows);
        memcpy(want, rows, (count + 2) * sizeof *rows);
        memset(want + 1, 0, count * sizeof *want);
        if (test_peer_release(&count, rows + 1, peer + 1) || count != 8*n ||
                memcmp(before, peer, sizeof peer) || memcmp(want, rows, (count + 2) * sizeof *rows)) {
            fprintf(stderr, "peer release failed at %u topics\n", n);
            return 1;
        }
        ++cases;
    }
    printf("peer release passed %u cases\n", cases);
    return cases == 4096 ? 0 : 1;
}
