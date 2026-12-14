#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t test_on_sent(uint64_t *state, const uint64_t *event);

enum {
    table = 2016,
    stride = 1680,
    inflight = 144,
    slots = 3,
    state_size = table + slots * stride,
};

int main(void)
{
    const uint64_t guard = UINT64_C(0x8172635445362718);
    const uint64_t values[] = {0, 1, 2, 3, UINT32_MAX, UINT64_C(1) << 32,
                               UINT64_C(1) << 63, UINT64_MAX - 1, UINT64_MAX};
    const struct {
        uint64_t handle;
        unsigned slot;
        int hit;
    } handles[] = {
        {0, 0, 1},
        {UINT64_C(0x0000000100000000), 0, 0},
        {UINT64_C(0x0000000100000001), 1, 0},
        {UINT64_C(0xffffffff00000002), 2, 1},
        {UINT64_C(0xfffffffe00000002), 2, 0},
        {UINT64_C(0xffffffff00000003), 0, 0},
        {UINT64_MAX, 0, 0},
    };
    _Alignas(8) uint64_t state[state_size / 8];
    uint64_t expected[state_size / 8];
    unsigned tests = 0;
    for (unsigned h = 0; h < sizeof(handles) / sizeof(handles[0]); ++h) {
        for (unsigned a = 0; a < sizeof(values) / sizeof(values[0]); ++a) {
            for (unsigned b = 0; b < sizeof(values) / sizeof(values[0]); ++b) {
                for (unsigned word = 0; word < sizeof(state) / sizeof(state[0]); ++word)
                    state[word] = guard ^ word;
                state[0] = state_size;
                state[1296 / 8] = table;
                state[1304 / 8] = slots;
                state[table / 8] = UINT64_C(0x100000000);
                state[(table + stride) / 8] = 1;
                state[(table + 2 * stride) / 8] = UINT64_MAX;
                unsigned word = (table + handles[h].slot * stride + inflight) / 8;
                state[word] = values[a];
                memcpy(expected, state, sizeof(state));
                if (handles[h].hit)
                    expected[word] = values[b] < values[a] ? values[a] - values[b] : 0;
                _Alignas(8) uint64_t event[] = {guard, 32, 5, handles[h].handle, values[b], guard};
                uint64_t preserved[sizeof(event) / sizeof(event[0])];
                memcpy(preserved, event, sizeof(event));
                uint64_t status = test_on_sent(state, event + 1);
                if (status != (handles[h].hit ? 0u : 2u) ||
                    memcmp(expected, state, sizeof(state)) ||
                    memcmp(preserved, event, sizeof(event))) {
                    fprintf(stderr, "SENT mismatch in case %u, old %u, count %u\n", h, a, b);
                    return EXIT_FAILURE;
                }
                ++tests;
            }
        }
    }
    printf("on-sent: %u aligned-buffer lookup, saturation and rollback vectors passed\n", tests);
    return EXIT_SUCCESS;
}
