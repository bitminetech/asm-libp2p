#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern uint64_t test_stream_handle(const uint64_t *, const uint64_t *, uint64_t *);

int main(void) {
    const size_t table_start = 2056;
    const size_t stride = 368;
    const size_t count = 1048576;
    const uint64_t guard = UINT64_C(0xc335da058a26ce21);
    static const struct {
        uint32_t index;
        uint32_t generation;
    } cases[] = {
        {0, 0}, {1, 1}, {127, 0x80000000}, {128, 0x12345678}, {1048575, UINT32_MAX},
    };
    uint64_t *state = calloc(1, table_start + count * stride);
    if (!state)
        return EXIT_FAILURE;
    state[1312 / 8] = table_start;
    state[1320 / 8] = count;
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); ++i) {
        const uint64_t offset = table_start + cases[i].index * stride;
        const uint64_t header = UINT64_C(0xfeedabc000000000) | cases[i].generation;
        const uint64_t packed = (uint64_t)cases[i].generation << 32 | cases[i].index;
        uint64_t input[] = {guard, offset, guard};
        uint64_t output[] = {guard, guard, guard};
        state[offset / 8] = header;
        const uint64_t status = test_stream_handle(state, &input[1], &output[1]);
        if (status != 0 || output[1] != packed || output[0] != guard ||
            output[2] != guard || input[0] != guard || input[1] != offset ||
            input[2] != guard || state[1312 / 8] != table_start ||
            state[1320 / 8] != count || state[offset / 8] != header) {
            fprintf(stderr, "stream handle ABI mismatch in case %zu\n", i);
            free(state);
            return EXIT_FAILURE;
        }
    }
    free(state);
    puts("stream handle pointer ABI vectors passed");
    return EXIT_SUCCESS;
}
