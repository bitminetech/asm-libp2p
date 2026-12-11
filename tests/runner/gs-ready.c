#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

struct peer_prefix {
    uint32_t adjacent;
    uint32_t state;
    uint8_t untouched[64];
    uint64_t flags;
    uint64_t outbound;
};

_Static_assert(offsetof(struct peer_prefix, state) == 4, "peer state offset");
_Static_assert(offsetof(struct peer_prefix, flags) == 72, "peer flags offset");
_Static_assert(offsetof(struct peer_prefix, outbound) == 80, "peer outbound offset");
_Static_assert(sizeof(struct peer_prefix) == 88, "borrowed peer extent");

extern uint64_t ASM_ABI test_gs_ready(const struct peer_prefix *peer, uint64_t *ready);

int main(void)
{
    static const struct {
        uint32_t state;
        uint64_t flags;
        uint64_t outbound;
        uint64_t ready;
    } vectors[] = {
        {0, 2, 0, 0}, {2, 2, 0, 0}, {UINT32_MAX, 2, 0, 0},
        {1, 0, 0, 0}, {1, UINT64_MAX ^ 2, 0, 0}, {1, 2, UINT64_MAX, 0},
        {1, 2, 0, 1}, {1, UINT64_MAX, UINT64_MAX - 1, 1},
        {1, UINT64_C(0x8000000000000002), UINT64_C(0x8000000000000000), 1},
    };
    const uint64_t guard = UINT64_C(0x8172635445362718);
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        _Alignas(8) struct peer_prefix peer;
        memset(&peer, 0xa5, sizeof(peer));
        peer.state = vectors[i].state;
        peer.flags = vectors[i].flags;
        peer.outbound = vectors[i].outbound;
        const struct peer_prefix before = peer;
        _Alignas(8) uint64_t ready[3] = {guard, UINT64_MAX, guard};
        if (test_gs_ready(&peer, &ready[1]) != 0 ||
            ready[0] != guard || ready[1] != vectors[i].ready || ready[2] != guard ||
            memcmp(&peer, &before, sizeof(peer)) != 0) {
            fprintf(stderr, "GossipSub readiness vector %zu failed\n", i);
            return 1;
        }
    }
    puts("GossipSub readiness pointer ABI vectors passed");
    return 0;
}
