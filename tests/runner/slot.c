#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t test_slot(const uint64_t *, const uint64_t *, const uint64_t *, uint64_t *);

int main(void) {
    const uint64_t strides[] = {1680, 368, 184, 96};
    const uint64_t base = 2008;
    const uint64_t guard = UINT64_C(0xc335da058a26ce21);
    for (unsigned t = 0; t < sizeof(strides) / sizeof(strides[0]); ++t) {
        const uint64_t stride = strides[t];
        const uint64_t descriptors[3] = {base, 3, stride};
        const uint64_t second = base + stride;
        const uint64_t third = second + stride;
        uint64_t state[(2008 + 3 * 1680) / 8] = {0};
        const uint64_t first_header = UINT64_C(1) << 32;
        const uint64_t middle_header = UINT32_MAX;
        const uint64_t last_header = UINT64_MAX;
        state[base / 8] = first_header;
        state[second / 8] = middle_header;
        state[third / 8] = last_header;
        const struct {
            uint64_t handle;
            uint64_t offset;
        } cases[] = {
            {0, base},
            {UINT64_C(1) << 32, 0},
            {UINT64_C(0xffffffff00000001), 0},
            {UINT64_C(0xffffffff00000002), third},
            {UINT64_C(0xfffffffe00000002), 0},
            {UINT64_C(0xffffffff00000003), 0},
            {UINT64_MAX, 0}
        };
        for (unsigned i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
            uint64_t result[3] = {guard, guard, guard};
            if (test_slot(state, descriptors, &cases[i].handle, &result[1]) != 0 ||
                result[1] != cases[i].offset || result[0] != guard || result[2] != guard ||
                state[base / 8] != first_header || state[second / 8] != middle_header ||
                state[third / 8] != last_header) {
                fputs("slot lookup result, status, or frame mismatch\n", stderr);
                return EXIT_FAILURE;
            }
        }
        uint64_t zero = 0, result = guard;
        const uint64_t empty[3] = {base, 0, stride};
        if (test_slot(state, empty, &zero, &result) || result != 0)
            return EXIT_FAILURE;
    }
    puts("slot lookup pointer ABI vectors passed");
}
