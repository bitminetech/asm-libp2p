#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern uint64_t CORE_ABI test_gossip_in_ready(uint64_t *state, const uint64_t *query);

enum {
    stream_offset = 1312 / 8,
    stream_count = 1320 / 8,
    peer_offset = 1328 / 8,
    peer_count = 1336 / 8,
    stream_stride = 368 / 8,
    peer_stride = 184 / 8,
    stream_peer = 56 / 8,
    peer_flags = 72 / 8,
    peer_inbound = 88 / 8,
    streams = 5,
    peers = 7
};

static int check(size_t stream, size_t peer, uint64_t flags, size_t origin,
                 uint64_t old_index, uint64_t canary)
{
    uint64_t state[960], expected[960];
    for (size_t i = 0; i < sizeof(state) / sizeof(state[0]); ++i)
        state[i] = canary ^ (uint64_t)i;
    size_t stream_table = origin;
    size_t peer_table = stream_table + streams * stream_stride + 11;
    size_t stream_start = stream_table + stream * stream_stride;
    size_t peer_start = peer_table + peer * peer_stride;
    state[0] = sizeof(state);
    state[stream_offset] = stream_table * 8;
    state[stream_count] = streams;
    state[peer_offset] = peer_table * 8;
    state[peer_count] = peers;
    state[stream_start + stream_peer] = peer;
    state[peer_start + peer_flags] = flags;
    state[peer_start + peer_inbound] = old_index;
    memcpy(expected, state, sizeof(state));
    expected[peer_start + peer_flags] = flags & ~UINT64_C(112);
    expected[peer_start + peer_inbound] = stream;
    uint64_t query[] = {canary, stream_start * 8, ~canary};

    uint64_t status = test_gossip_in_ready(state, query + 1);
    return status == 0 &&
        query[0] == canary && query[1] == stream_start * 8 && query[2] == ~canary &&
        memcmp(state, expected, sizeof(state)) == 0;
}

int main(void)
{
    static const uint64_t outside[] = {0, UINT64_MAX & ~UINT64_C(112),
        UINT64_C(0x900102040810200f)};
    static const size_t origins[] = {251, 321, 417};
    static const uint64_t old_indexes[] = {0, 2, UINT64_MAX};
    size_t cases = 0;

    for (size_t stream = 0; stream < streams; ++stream)
        for (size_t peer = 0; peer < peers; ++peer)
            for (uint64_t bits = 0; bits < 8; ++bits)
                for (size_t p = 0; p < sizeof(outside) / sizeof(outside[0]); ++p)
                    for (size_t o = 0; o < sizeof(origins) / sizeof(origins[0]); ++o)
                        for (size_t i = 0; i < sizeof(old_indexes) / sizeof(old_indexes[0]); ++i) {
                            if (!check(stream, peer, outside[p] | (bits << 4), origins[o],
                                       old_indexes[i], UINT64_C(0x8172635445362718) ^ cases)) {
                                fprintf(stderr, "GossipInReady vector %zu failed\n", cases);
                                return 1;
                            }
                            ++cases;
                        }
    printf("GossipInReady: %zu aligned-buffer vectors passed\n", cases);
    return 0;
}
