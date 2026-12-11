#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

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

extern uint64_t ASM_ABI test_peer_conns(const void *, const uint64_t *, uint64_t *);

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

static int run_case(const unsigned char *state, uint64_t key, uint64_t expected)
{
    const uint64_t guard = UINT64_C(0x84652914dac731b0);
    uint64_t query[3] = {guard, key, guard};
    uint64_t output[3] = {guard, UINT64_MAX, guard};
    uint64_t status = test_peer_conns(state, &query[1], &output[1]);
    return status == 0 && output[0] == guard && output[1] == expected && output[2] == guard &&
        query[0] == guard && query[1] == key && query[2] == guard;
}

int main(void)
{
    const size_t table = header + 32;
    const size_t extent = table + max_connections * (size_t)stride;
    const uint64_t key = UINT64_C(0x100000005);
    unsigned char *state = calloc(extent, 1);
    if (!state)
        return 1;

    word(state, extent, 8);
    word(state + connection_offset_field, table, 8);
    if (!run_case(state, key, 0))
        goto failed;

    word(state + connection_count_field, 6, 8);
    record(state, table, 0, 6, key);
    record(state, table, 1, 5, key);
    record(state, table, 2, UINT32_C(0x80000006), key);
    record(state, table, 3, 6, 5);
    record(state, table, 4, 6, key);
    record(state, table, 5, 6, key);
    if (!run_case(state, key, 3) || !run_case(state, 5, 1) || !run_case(state, UINT64_MAX, 0))
        goto failed;

    word(state + connection_count_field, max_connections, 8);
    record(state, table, max_connections - 1, 6, UINT64_MAX);
    if (!run_case(state, UINT64_MAX, 1))
        goto failed;
    for (size_t i = 0; i < max_connections; ++i)
        record(state, table, i, 6, key);
    if (!run_case(state, key, max_connections) || !run_case(state, UINT64_MAX, 0))
        goto failed;

    for (size_t count = 1; count <= 256; ++count) {
        uint64_t matches = 0;
        word(state + connection_count_field, count, 8);
        for (size_t i = 0; i < count; ++i) {
            const uint32_t phase = (uint32_t)((i * 11 + count * 7) % 9);
            const uint64_t peer = (i ^ count) & 1 ? key : 5;
            record(state, table, i, phase, peer);
            matches += phase == 6 && peer == key;
        }
        if (!run_case(state, key, matches))
            goto failed;
    }

    free(state);
    puts("peer connection count pointer ABI vectors passed");
    return 0;

failed:
    fprintf(stderr, "peer connection count vector failed\n");
    free(state);
    return 1;
}
