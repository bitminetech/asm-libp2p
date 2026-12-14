#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

enum {
    peer_offset_field = 1328,
    peer_count_field = 1336,
    state_header = 2008,
    stride = 184,
    occupancy_field = 4,
    length_field = 16,
    id_field = 24,
    id_extent = 48,
    max_peers = 65535,
};

extern uint64_t ASM_ABI test_peer_find(const void *, const void *, const uint64_t *, uint64_t *);

static void put_word(unsigned char *dest, uint64_t value, size_t width)
{
    for (size_t i = 0; i < width; ++i)
        dest[i] = (unsigned char)(value >> (8 * i));
}

static unsigned char *record(unsigned char *state, size_t table, size_t index,
                             unsigned occupancy, size_t length, const unsigned char *id)
{
    unsigned char *slot = state + table + index * stride;
    put_word(slot + occupancy_field, occupancy, 4);
    put_word(slot + length_field, length, 8);
    memcpy(slot + id_field, id, id_extent);
    return slot;
}

static int run_case(const unsigned char *state, const unsigned char *id, size_t length,
                    uint64_t expected)
{
    const uint64_t guard = UINT64_C(0x84652914dac731b0);
    uint64_t query_length[3] = {guard, length, guard};
    uint64_t output[3] = {guard, UINT64_MAX, guard};
    _Alignas(8) unsigned char query[id_extent];
    memcpy(query, id, sizeof(query));
    uint64_t status = test_peer_find(state, query, &query_length[1], &output[1]);
    return status == 0 && output[0] == guard && output[1] == expected && output[2] == guard &&
        query_length[0] == guard && query_length[1] == length && query_length[2] == guard &&
        memcmp(query, id, id_extent) == 0;
}

int main(void)
{
    const size_t table = state_header + 32;
    const size_t extent = table + max_peers * (size_t)stride;
    unsigned char *state = calloc(extent, 1);
    unsigned char *before = malloc(extent);
    unsigned char id[id_extent], modified[id_extent];
    if (!state || !before)
        goto failed;
    for (size_t i = 0; i < sizeof(id); ++i)
        id[i] = (unsigned char)(i * 19 + 7);
    memcpy(modified, id, sizeof(id));
    modified[47] ^= 255;
    put_word(state, extent, 8);
    put_word(state + peer_offset_field, table, 8);

    if (!run_case(state, id, 48, 0))
        goto failed;
    put_word(state + peer_count_field, 5, 8);
    record(state, table, 0, 0, 48, id);
    record(state, table, 1, 2, 47, id);
    record(state, table, 2, 2, 48, id);
    record(state, table, 3, 1, 48, id);
    record(state, table, 4, 1, 0, modified);
    memcpy(before, state, extent);
    if (!run_case(state, modified, 48, 0) ||
        !run_case(state, modified, 47, table + stride) ||
        !run_case(state, id, 48, table + 2 * stride) ||
        !run_case(state, id, 0, table + 4 * stride) ||
        memcmp(state, before, extent) != 0)
        goto failed;

    put_word(state + peer_count_field, max_peers, 8);
    record(state, table, max_peers - 1, 2, 48, modified);
    if (!run_case(state, modified, 48, table + (max_peers - 1) * (size_t)stride))
        goto failed;

    for (size_t n = 0; n <= id_extent; ++n) {
        put_word(state + peer_count_field, 6, 8);
        for (size_t i = 0; i < 6; ++i)
            record(state, table, i, 0, 48, modified);
        record(state, table, 2, 2, n, id);
        for (size_t byte = 0; byte < id_extent; ++byte) {
            memcpy(modified, id, sizeof(id));
            modified[byte] ^= 128;
            if (!run_case(state, modified, n, byte < n ? 0 : table + 2 * stride))
                goto failed;
        }
    }

    free(before);
    free(state);
    puts("peer-find: 2358 pointer ABI vectors passed");
    return 0;

failed:
    fprintf(stderr, "peer-find vector failed\n");
    free(before);
    free(state);
    return 1;
}
