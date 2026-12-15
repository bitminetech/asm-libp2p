#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern CORE_ABI uint64_t test_on_stream_reset(uint64_t *, const uint64_t *);

static const uint64_t guard = UINT64_C(0xb138df76390af554);
static unsigned vectors;

static int check(uint64_t *state, uint64_t handle, uint64_t expected)
{
    uint64_t input[] = {guard, 24, 12, handle, guard};
    const uint64_t original[] = {guard, 24, 12, handle, guard};
    const uint64_t flags = expected ? state[expected / 8 + 3] : 0;
    uint64_t status = test_on_stream_reset(state, &input[1]);
    vectors++;
    if (status || memcmp(input, original, sizeof input) ||
        (expected && state[expected / 8 + 3] != ((flags | 32) & ~UINT64_C(128)))) {
        fprintf(stderr, "reset case %u failed, handle %" PRIx64 "\n", vectors, handle);
        return 0;
    }
    return 1;
}

static int small_table(void)
{
    enum { start = 2008, stride = 368, count = 3, extent = start + count * stride + 64 };
    const uint32_t generations[] = {0, 1, 0x80000000, UINT32_MAX};
    const uint64_t kinds[] = {0, 1, 2, 3, 4, UINT64_C(0x100000003), UINT64_MAX};
    const uint64_t flags[] = {0, 127, 128, 129, 255, 256, UINT64_C(0x8000000000000000), UINT64_MAX};
    uint64_t state[extent / 8] = {0};
    uint64_t copy[extent / 8];
    state[0] = extent;
    state[1464/8] = extent - 64;
    state[1472/8] = state[1976/8] = 64;
    state[(extent-64)/8] = 6;
    for (unsigned j = 0; j < 48; ++j) state[1592/8+j] = UINT64_MAX;
    state[1312 / 8] = start;
    state[1320 / 8] = count;

    for (unsigned index = 0; index <= count; index++) {
        const unsigned slot = index < count ? index : count - 1;
        const uint64_t offset = start + slot * stride;
        uint64_t *record = &state[offset / 8];
        for (unsigned g = 0; g < sizeof(generations) / sizeof(*generations); g++)
        for (unsigned wanted = 0; wanted < sizeof(generations) / sizeof(*generations); wanted++)
        for (unsigned live = 0; live < 3; live++)
        for (unsigned kind = 0; kind < sizeof(kinds) / sizeof(*kinds); kind++)
        for (unsigned flag = 0; flag < sizeof(flags) / sizeof(*flags); flag++) {
            uint64_t header_live = live == 2 ? UINT32_MAX : live;
            record[0] = (header_live << 32) | generations[g];
            record[3] = flags[flag];
            record[4] = kinds[kind];
            record[11] = record[12] = UINT64_MAX;
            memcpy(copy, state, sizeof(state));
            uint64_t handle = ((uint64_t)generations[wanted] << 32) | index;
            uint64_t expected = index < count && g == wanted && live &&
                                kinds[kind] == 3 && (flags[flag] & 128) ? offset : 0;
            if (expected) copy[expected / 8 + 3] = (flags[flag] | 32) & ~UINT64_C(128);
            if (!check(state, handle, expected) || memcmp(copy, state, sizeof(state)))
                return 0;
        }
    }
    return check(state, UINT64_MAX, 0);
}

static int full_index_range(void)
{
    const uint64_t start = 4048, stride = 368, count = 1048576;
    const uint64_t last = start + (count - 1) * stride;
    const uint64_t extent = last + stride + 64;
    uint64_t *state = calloc(extent / 8, sizeof(*state));
    if (!state)
        return 0;
    state[0] = extent;
    state[1464/8] = extent - 64;
    state[1472/8] = state[1976/8] = 64;
    state[(extent-64)/8] = 6;
    for (unsigned j = 0; j < 48; ++j) state[1592/8+j] = UINT64_MAX;
    state[1312 / 8] = start;
    state[1320 / 8] = count;
    state[last / 8] = UINT64_MAX;
    state[last / 8 + 3] = 128;
    state[last / 8 + 4] = 3;
    state[last / 8 + 11] = state[last / 8 + 12] = UINT64_MAX;
    const uint64_t handle = UINT64_C(0xffffffff00000000) | (count - 1);
    int ok = check(state, handle, last) && check(state, handle + 1, 0) &&
             check(state, handle - 1, 0) && check(state, UINT64_MAX, 0) &&
             state[last / 8] == UINT64_MAX &&
             state[last / 8 + 3] == 32 && state[last / 8 + 4] == 3;
    free(state);
    return ok;
}

static int queued(void)
{
    enum { start = 2048, base = 4096, cap = 65536 };
    static uint64_t state[(base+cap)/8];
    for (unsigned order = 6; order <= 16; ++order)
    for (unsigned pattern = 0; pattern < 4; ++pattern) {
        const unsigned size = 1u << order, count = cap/size;
        memset(state, 0, sizeof state);
        state[0] = sizeof state;
        state[1312/8] = start;
        state[1320/8] = 1;
        state[1464/8] = base;
        state[1472/8] = state[1976/8] = cap;
        for (unsigned j = 0; j < 48; ++j) state[1592/8+j] = UINT64_MAX;
        uint64_t *row = state + start/8;
        row[0] = UINT64_C(0x100000005);
        row[3] = UINT64_MAX;
        row[4] = 3;
        row[11] = UINT64_MAX;
        row[13] = count * (size-32);
        for (unsigned i = count; i; --i) {
            const unsigned block = base + ((i-1) ^ ((0x5555 * pattern) & (count-1))) * size;
            state[block/8] = order;
            state[block/8+2] = row[11];
            row[11] = block+16;
            if (i == count) row[12] = row[11];
        }
        if (!check(state, UINT64_C(5)<<32, start) || state[1976/8] ||
            row[11] != UINT64_MAX || row[12] != UINT64_MAX || row[13] ||
            state[1592/8+16] || state[base/8] != UINT64_C(0x100000010) ||
            !check(state, UINT64_C(5)<<32, 0)) return 0;
    }
    return 1;
}

int main(void)
{
    if (!small_table() || !full_index_range() || !queued()) {
        fputs("OnStreamReset aligned buffers changed or reset differs\n", stderr);
        return EXIT_FAILURE;
    }
    printf("application stream reset: %u state transition vectors passed\n", vectors);
    return EXIT_SUCCESS;
}
