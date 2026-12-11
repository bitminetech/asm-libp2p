#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t test_peer(const uint64_t *, const uint64_t *, uint64_t *);

static int vectors(uint64_t start, uint32_t count)
{
    const uint64_t stride = 184;
    const uint64_t extent = start + count * stride;
    uint64_t *state = calloc(extent / 8, sizeof(*state));
    if (!state)
        return 0;
    state[0] = extent;
    state[1328 / 8] = start;
    state[1336 / 8] = count;

    const uint64_t last = start + (count - 1) * stride;
    state[start / 8] = UINT64_C(0x100000000);
    state[(start + stride) / 8] = UINT32_MAX;
    state[(start + 2 * stride) / 8] = UINT64_C(0x200000000);
    state[(start + 3 * stride) / 8] = UINT64_C(0xffffffff00000000);
    state[last / 8] = UINT64_C(0x1ffffffff);
    const struct {
        uint64_t handle, offset;
    } cases[] = {
        {0, start},
        {UINT64_C(0x100000000), 0},
        {UINT64_C(0xffffffff00000001), 0},
        {2, 0},
        {3, 0},
        {UINT64_C(0xffffffff00000000) | (count - 1), last},
        {UINT64_C(0xfffffffe00000000) | (count - 1), 0},
        {UINT64_C(0xffffffff00000000) | count, 0},
        {UINT64_MAX, 0},
    };

    const uint64_t guard = UINT64_C(0x8172635445362718);
    int ok = 1;
    for (unsigned i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        uint64_t input[3] = {guard, cases[i].handle, guard};
        uint64_t result[3] = {guard, UINT64_MAX, guard};
        ok &= test_peer(state, &input[1], &result[1]) == 0;
        ok &= input[0] == guard && input[1] == cases[i].handle && input[2] == guard;
        ok &= result[0] == guard && result[1] == cases[i].offset && result[2] == guard;
        ok &= state[0] == extent && state[1328 / 8] == start && state[1336 / 8] == count;
        ok &= state[start / 8] == UINT64_C(0x100000000) &&
              state[(start + stride) / 8] == UINT32_MAX &&
              state[(start + 2 * stride) / 8] == UINT64_C(0x200000000) &&
              state[(start + 3 * stride) / 8] == UINT64_C(0xffffffff00000000) &&
              state[last / 8] == UINT64_C(0x1ffffffff);
    }
    free(state);
    return ok;
}

int main(void)
{
    if (!vectors(2008, 5) || !vectors(4048, 65535)) {
        fputs("peer lookup result, status, or frame mismatch\n", stderr);
        return EXIT_FAILURE;
    }
    puts("peer lookup pointer ABI vectors passed");
}
