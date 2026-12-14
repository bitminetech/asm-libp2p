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

extern CORE_ABI uint64_t test_app_stream(const uint64_t *, const uint64_t *, uint64_t *);

static const uint64_t guard = UINT64_C(0xb138df76390af554);
static unsigned vectors;

static int check(uint64_t *state, uint64_t handle, uint64_t expected)
{
    uint64_t input[] = {guard, handle, guard};
    uint64_t output[] = {guard, UINT64_MAX, guard};
    uint64_t status = test_app_stream(state, &input[1], &output[1]);
    vectors++;
    if (status || output[1] != expected || output[0] != guard || output[2] != guard ||
        input[0] != guard || input[1] != handle || input[2] != guard) {
        fprintf(stderr, "app stream handle %" PRIx64 " returned %" PRIu64
                " / %" PRIu64 ", expected %" PRIu64 "\n",
                handle, status, output[1], expected);
        return 0;
    }
    return 1;
}

static int small_table(void)
{
    enum { start = 2008, stride = 368, count = 3, extent = start + count * stride };
    const uint32_t generations[] = {0, 1, 0x80000000, UINT32_MAX};
    const uint64_t kinds[] = {0, 1, 2, 3, 4, UINT64_C(0x100000003), UINT64_MAX};
    const uint64_t flags[] = {0, 127, 128, 129, 255, 256, UINT64_C(0x8000000000000000), UINT64_MAX};
    uint64_t state[extent / 8] = {0};
    uint64_t copy[extent / 8];
    state[0] = extent;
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
            memcpy(copy, state, sizeof(state));
            uint64_t handle = ((uint64_t)generations[wanted] << 32) | index;
            uint64_t expected = index < count && g == wanted && live &&
                                kinds[kind] == 3 && (flags[flag] & 128) ? offset : 0;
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
    const uint64_t extent = last + stride;
    uint64_t *state = calloc(extent / 8, sizeof(*state));
    if (!state)
        return 0;
    state[0] = extent;
    state[1312 / 8] = start;
    state[1320 / 8] = count;
    state[last / 8] = UINT64_MAX;
    state[last / 8 + 3] = 128;
    state[last / 8 + 4] = 3;
    const uint64_t handle = UINT64_C(0xffffffff00000000) | (count - 1);
    int ok = check(state, handle, last) && check(state, handle + 1, 0) &&
             check(state, handle - 1, 0) && check(state, UINT64_MAX, 0) &&
             state[last / 8] == UINT64_MAX &&
             state[last / 8 + 3] == 128 && state[last / 8 + 4] == 3;
    free(state);
    return ok;
}

int main(void)
{
    if (!small_table() || !full_index_range()) {
        fputs("AppStream aligned buffers changed or lookup differs\n", stderr);
        return EXIT_FAILURE;
    }
    printf("app stream: %u aligned-buffer lookup vectors passed\n", vectors);
    return EXIT_SUCCESS;
}
