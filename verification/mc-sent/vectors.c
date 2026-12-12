#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

enum { HEADER_WORDS = 10, PEERS = 65535, ENTRY_WORDS = HEADER_WORDS + (PEERS + 31) / 32 };

extern CORE_ABI uint64_t test_mc_sent(uint64_t *entry, const uint64_t *query, uint64_t *allowed);

static int check(uint64_t peer, uint64_t limit, uint64_t old) {
    _Alignas(8) uint64_t storage[ENTRY_WORDS + 2];
    _Alignas(8) uint64_t expected[ENTRY_WORDS + 2];
    _Alignas(8) const uint64_t query[] = {peer, limit};
    _Alignas(8) uint64_t output[] = {0xabc321, UINT64_MAX, 0x975426};
    const uint64_t count_limit = limit < 3 ? limit : 3;
    const uint64_t allowed = old < count_limit;
    const unsigned shift = 2 * (peer % 32);
    const size_t slot = 1 + HEADER_WORDS + peer / 32;
    const uint64_t mask = UINT64_C(3) << shift;
    for (size_t i = 0; i < ENTRY_WORDS + 2; i++) {
        storage[i] = UINT64_C(0xd376a98f15b4e027) ^ (UINT64_C(0x102030405060708) * i);
    }
    storage[slot] = (storage[slot] & ~mask) | (old << shift);
    memcpy(expected, storage, sizeof(storage));
    if (allowed) {
        expected[slot] = (expected[slot] & ~mask) | ((old + 1) << shift);
    }
    const uint64_t status = test_mc_sent(storage + 1, query, output + 1);
    if (status || output[0] != 0xabc321 || output[1] != allowed || output[2] != 0x975426 ||
            query[0] != peer || query[1] != limit || memcmp(expected, storage, sizeof(storage))) {
        fprintf(stderr, "mc_sent mismatch for peer=%" PRIu64 " limit=%" PRIu64 " count=%" PRIu64 "\n",
                peer, limit, old);
        return 1;
    }
    return 0;
}

int main(void) {
    const uint64_t peers[] = {0, 1, 30, 31, 32, 33, 63, 64, PEERS - 1};
    const uint64_t limits[] = {0, 1, 2, 3, 4, UINT64_C(1) << 63, UINT64_MAX};
    for (size_t p = 0; p < sizeof(peers) / sizeof(peers[0]); p++) {
        for (size_t l = 0; l < sizeof(limits) / sizeof(limits[0]); l++) {
            for (uint64_t old = 0; old <= 3; old++) {
                if (check(peers[p], limits[l], old)) {
                    return 1;
                }
            }
        }
    }
    puts("McSent vectors passed 252 aligned-buffer cases");
    return 0;
}
