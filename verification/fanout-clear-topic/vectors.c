/* Exercise the exact local entry with independently generated expected state. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    state_extent = 0,
    peer_count_field = 1336,
    topic_table_field = 1344,
    topic_count_field = 1352,
    peer_topic_table_field = 1360,
    header_size = 2008,
    topic_stride = 456,
    fanout_count_field = 296,
    peer_topic_stride = 64,
    member_bit = 4,
    guard = 24
};

/* Use the common core calling convention on Windows x86-64. */
#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_fanout_clear_topic(void *state, const uint64_t *query);

static void store_word(unsigned char *state, size_t offset, uint64_t value)
{
    for (unsigned i = 0; i < 8; ++i) {
        state[offset + i] = (unsigned char)(value >> (8 * i));
    }
}

static int membership(size_t peer, size_t peers, unsigned pattern)
{
    switch (pattern) {
    case 0: return 0;
    case 1: return 1;
    case 2: return peer == 0;
    case 3: return peer + 1 == peers;
    case 4: return (peer & 1) == 0;
    default: return peer % 5 < 2;
    }
}

static int check(size_t peers, size_t topics, size_t selected, unsigned pattern,
                 unsigned layout)
{
    const size_t topic_bytes = topics * topic_stride;
    const size_t peer_topic_bytes = peers * topics * peer_topic_stride;
    const size_t first = header_size + 8 * layout;
    const size_t topic_table = layout == 2 ? first + peer_topic_bytes + 24 : first;
    const size_t peer_topic_table = layout == 2 ? first : first + topic_bytes + 32;
    const size_t extent = first + topic_bytes + peer_topic_bytes + 64;
    const size_t bytes = extent + 2 * guard;
    unsigned char *actual = malloc(bytes);
    unsigned char *expected = malloc(bytes);
    if (actual == NULL || expected == NULL) {
        free(actual);
        free(expected);
        return 0;
    }

    for (size_t i = 0; i < bytes; ++i) {
        actual[i] = (unsigned char)((i * 109) ^ (i >> 3) ^ (layout * 19));
    }
    unsigned char *state = actual + guard;
    store_word(state, state_extent, extent);
    store_word(state, peer_count_field, peers);
    store_word(state, topic_table_field, topic_table);
    store_word(state, topic_count_field, topics);
    store_word(state, peer_topic_table_field, peer_topic_table);

    for (size_t topic = 0; topic < topics; ++topic) {
        uint64_t count = 0;
        for (size_t peer = 0; peer < peers; ++peer) {
            const uint64_t flags = (UINT64_C(0xfedcba9876543210) ^ ((peer + 3 * topic) << 4))
                | (membership(peer, peers, (pattern + topic + 6 - selected % 6) % 6) ? member_bit : 0);
            const size_t offset = peer_topic_table + (peer * topics + topic) * peer_topic_stride;
            store_word(state, offset, flags);
            count += (flags & member_bit) != 0;
        }
        store_word(state, topic_table + topic * topic_stride + fanout_count_field, count);
    }
    memcpy(expected, actual, bytes);

    const size_t index_offset = topic_table + selected * topic_stride;
    store_word(expected + guard, index_offset + fanout_count_field, 0);
    for (size_t peer = 0; peer < peers; ++peer) {
        const size_t offset = peer_topic_table + (peer * topics + selected) * peer_topic_stride;
        expected[guard + offset] &= (unsigned char)~member_bit;
    }
    uint64_t query[] = {UINT64_C(0x9876812300112233), selected, index_offset, UINT64_C(0x4566098376)};
    uint64_t saved_query[4];
    memcpy(saved_query, query, sizeof(query));

    const uint64_t status = test_fanout_clear_topic(state, query + 1);
    const int passed = status == 0 && memcmp(actual, expected, bytes) == 0
        && memcmp(query, saved_query, sizeof(query)) == 0;
    if (!passed) {
        fprintf(stderr, "fanout mismatch peers=%zu topics=%zu index=%zu pattern=%u layout=%u\n",
                peers, topics, selected, pattern, layout);
    }
    free(actual);
    free(expected);
    return passed;
}

int main(void)
{
    const size_t peer_counts[] = {0, 1, 2, 3, 7, 8, 17, 33};
    const size_t topic_counts[] = {1, 2, 5, 17};
    size_t cases = 0;
    for (size_t p = 0; p < sizeof(peer_counts) / sizeof(peer_counts[0]); ++p) {
        for (size_t t = 0; t < sizeof(topic_counts) / sizeof(topic_counts[0]); ++t) {
            for (size_t index = 0; index < topic_counts[t]; ++index) {
                for (unsigned pattern = 0; pattern < 6; ++pattern) {
                    for (unsigned layout = 0; layout < 3; ++layout) {
                        if (!check(peer_counts[p], topic_counts[t], index, pattern, layout)) return 1;
                        ++cases;
                    }
                }
            }
        }
    }
    if (!check(65535, 1, 0, 5, 2) || !check(1, 4096, 4095, 1, 1)) return 1;
    cases += 2;
    printf("FanoutClearTopic: %zu aligned-buffer vectors passed\n", cases);
    return 0;
}
