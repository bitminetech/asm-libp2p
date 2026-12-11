#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t test_handle(const uint64_t *, const uint64_t *, uint64_t *);

int main(void) {
    static const struct {
        uint64_t stride;
        uint64_t scale;
    } tables[] = {
        {1680, UINT64_C(0x1b1fb1fb2)},
        {368, UINT64_C(0x1d37a6f4e)},
        {184, UINT64_C(0x3a6f4de9c)},
        {96, UINT64_C(0xaaaaaaab)},
    };
    static const uint64_t indices[] = {0, 1, 127, 128, 1023};
    static const uint32_t generations[] = {0, 1, 0x80000000, 0x12345678, UINT32_MAX};
    const uint64_t guard = UINT64_C(0xc335da058a26ce21);
    for (unsigned t = 0; t < sizeof(tables) / sizeof(tables[0]); ++t) {
        const uint64_t start = 2008 + 8 * t;
        const uint64_t stride = tables[t].stride;
        const size_t bytes = start + 1024 * stride;
        uint64_t *state = calloc(1, bytes);
        uint64_t *original = calloc(1, bytes);
        if (!state || !original) {
            free(original);
            free(state);
            return EXIT_FAILURE;
        }
        for (unsigned i = 0; i < sizeof(indices) / sizeof(indices[0]); ++i) {
            uint64_t offset = start + indices[i] * stride;
            state[offset / 8] = (UINT64_C(0xfeedabc0) + i) << 32 | generations[i];
        }
        memcpy(original, state, bytes);
        for (unsigned i = 0; i < sizeof(indices) / sizeof(indices[0]); ++i) {
            uint64_t offset = start + indices[i] * stride;
            const uint64_t input[] = {offset, start, tables[t].scale};
            uint64_t output[] = {guard, guard, guard};
            const uint64_t packed = (uint64_t)generations[i] << 32 | indices[i];
            if (test_handle(state, input, &output[1]) != 0 ||
                output[1] != packed || output[0] != guard || output[2] != guard ||
                memcmp(state, original, bytes) != 0 ||
                input[0] != offset || input[1] != start || input[2] != tables[t].scale) {
                fprintf(stderr, "handle ABI mismatch in table %u, case %u\n", t, i);
                free(original);
                free(state);
                return EXIT_FAILURE;
            }
        }
        free(original);
        free(state);
    }
    puts("handle packing pointer ABI vectors passed");
}
