#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_libp2p_keep_outbound(uint32_t *list, const uint64_t *limits,
                                         const unsigned char *node);

enum { capacity = 65536, slots = 65535, state_size_field = 0, table_offset_field = 1328,
       peer_count_field = 1336, table_offset = 4096, stride = 184, flag_field = 72 };
static _Alignas(8) unsigned char node[table_offset + stride * slots];
static unsigned char expected_node[sizeof node];
static _Alignas(8) uint32_t list[capacity], expected[capacity];
static size_t incoming[capacity], outgoing[capacity];

static void put(size_t field, uint64_t value)
{
    memcpy(node + field, &value, sizeof value);
}

static int is_outbound(uint32_t peer, unsigned pattern)
{
    return (pattern >> (peer % 8)) & 1;
}

static int run(size_t count, uint64_t kept, uint64_t quota, unsigned pattern, int duplicates)
{
    const size_t peer_count = count;
    const size_t extent = table_offset + stride * peer_count;
    const size_t prefix = kept < count ? (size_t)kept : count;
    size_t inbound_count = 0, suffix_count = 0, prefix_count = 0;
    uint64_t limits[] = { kept, count, quota };
    const uint64_t expected_limits[] = { kept, count, quota };
    memset(node, 0xa5, extent);
    put(state_size_field, extent);
    put(table_offset_field, table_offset);
    put(peer_count_field, peer_count);
    for (size_t peer = 0; peer < peer_count; ++peer)
        put(table_offset + stride * peer + flag_field,
            UINT64_C(0xa5a5a5a5a5a5a5a4) | (unsigned)is_outbound((uint32_t)peer, pattern));
    memcpy(expected_node, node, extent);
    memset(list, 0x5a, sizeof list);
    for (size_t i = 0; i < count; ++i) {
        const size_t slot = duplicates ? i / 2 : i % peer_count;
        list[i] = (uint32_t)(peer_count - slot - 1);
        const int out = is_outbound(list[i], pattern);
        if (i < prefix) {
            if (out)
                ++prefix_count;
            else
                incoming[inbound_count++] = i;
        } else if (out) {
            outgoing[suffix_count++] = i;
        }
    }
    memcpy(expected, list, sizeof list);
    size_t exchanges = inbound_count < suffix_count ? inbound_count : suffix_count;
    const uint64_t missing = quota > prefix_count ? quota - prefix_count : 0;
    if (missing < exchanges)
        exchanges = (size_t)missing;
    for (size_t i = 0; i < exchanges; ++i) {
        const size_t prefix_pos = incoming[inbound_count - 1 - i];
        const size_t suffix_pos = outgoing[i];
        expected[prefix_pos] = list[suffix_pos];
        expected[suffix_pos] = list[prefix_pos];
    }
    const uint64_t status = test_libp2p_keep_outbound(list, limits, node);
    if (status || memcmp(limits, expected_limits, sizeof limits) ||
        memcmp(node, expected_node, extent) || memcmp(list, expected, sizeof list)) {
        fprintf(stderr, "count=%zu kept=%" PRIu64 " quota=%" PRIu64
                        " pattern=%x repeats=%d status=%" PRIu64 "\n",
                count, kept, quota, pattern, duplicates, status);
        return 1;
    }
    return 0;
}

int main(void)
{
    const uint64_t extremes[] = { 0, 1, 7, 8, 9, UINT64_MAX };
    for (unsigned pattern = 0; pattern < 256; ++pattern)
        for (size_t k = 0; k < sizeof extremes / sizeof *extremes; ++k)
            for (size_t q = 0; q < sizeof extremes / sizeof *extremes; ++q)
                if (run(8, extremes[k], extremes[q], pattern, 0) ||
                    run(8, extremes[k], extremes[q], pattern, 1))
                    return 1;
    if (run(0, UINT64_MAX, UINT64_MAX, 0, 0) ||
        run(slots, 32768, 32768, 0x99, 0) ||
        run(slots, 32768, UINT64_MAX, 0x5a, 1) ||
        run(slots, UINT64_MAX, UINT64_MAX, 0xff, 0))
        return 1;
    puts("PASS 18436 outbound retention vectors");
    return 0;
}
