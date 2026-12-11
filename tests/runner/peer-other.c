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
    connection_offset_field = 1296,
    connection_count_field = 1304,
    header = 2008,
    stride = 1680,
    phase_offset = 4,
    peer_offset = 16,
    max_connections = 65536,
};

struct query {
    uint64_t peer;
    uint64_t excluded;
};

extern uint64_t ASM_ABI test_peer_other(const void *, const struct query *, uint64_t *);

static void word(unsigned char *dest, uint64_t value, size_t width)
{
    for (size_t j = 0; j < width; ++j)
        dest[j] = (unsigned char)(value >> (8 * j));
}

static void record(unsigned char *state, size_t table, size_t index, uint32_t phase, uint64_t peer)
{
    unsigned char *slot = state + table + stride * index;
    word(slot + phase_offset, phase, 4);
    word(slot + peer_offset, peer, 8);
}

static int run_case(const unsigned char *state,
                    const struct query *query, uint64_t expected)
{
    const uint64_t guard = UINT64_C(0x84652914dac731b0);
    uint64_t output[3] = {guard, UINT64_MAX, guard};
    const struct query original = *query;
    uint64_t status = test_peer_other(state, query, &output[1]);
    return status == 0 && output[0] == guard && output[1] == expected && output[2] == guard &&
        memcmp(query, &original, sizeof(original)) == 0;
}

int main(void)
{
    const size_t table = header + 32;
    const size_t extent = table + max_connections * (size_t)stride;
    struct query query = {5, table};
    unsigned char *state = calloc(extent, 1);
    if (!state)
        return 1;

    word(state, extent, 8);
    word(state + connection_offset_field, table, 8);
    word(state + connection_count_field, 1, 8);
    record(state, table, 0, 6, 5);
    if (!run_case(state, &query, 0))
        goto failed;

    word(state + connection_count_field, 7, 8);
    record(state, table, 1, 5, 5);
    record(state, table, 2, UINT32_C(0x80000006), 5);
    record(state, table, 3, 6, UINT64_C(0x100000005));
    record(state, table, 4, 6, 5);
    record(state, table, 6, 6, 5);
    if (!run_case(state, &query, table + 4 * stride))
        goto failed;
    query.excluded = table + 4 * stride;
    if (!run_case(state, &query, table))
        goto failed;

    word(state + connection_count_field, max_connections, 8);
    record(state, table, 0, 0, 5);
    record(state, table, 4, 0, 5);
    record(state, table, 6, 0, 5);
    query.excluded = table;
    const uint64_t last = table + (max_connections - 1) * (size_t)stride;
    record(state, table, max_connections - 1, 6, 5);
    if (!run_case(state, &query, last))
        goto failed;
    query.excluded = last;
    if (!run_case(state, &query, 0))
        goto failed;

    free(state);
    puts("peer connection search pointer ABI vectors passed");
    return 0;

failed:
    fprintf(stderr, "peer connection search vector failed\n");
    free(state);
    return 1;
}
