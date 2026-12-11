#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_stream_conn(const unsigned char *state,
                                         const uint64_t *stream_offset, uint64_t *result);

static void put64(unsigned char *state, size_t offset, uint64_t value)
{
    memcpy(state + offset, &value, sizeof(value));
}

static int check(size_t conn_count, size_t stream_count, size_t stream_index, size_t conn_index,
                 size_t gap)
{
    const size_t conn_start = 2008 + gap;
    const size_t stream_start = conn_start + conn_count * 1680 + gap;
    const size_t extent = stream_start + stream_count * 368;
    unsigned char *state = calloc(1, extent);
    if (!state)
        return 0;
    put64(state, 0, extent);
    put64(state, 1296, conn_start);
    put64(state, 1304, conn_count);
    put64(state, 1312, stream_start);
    put64(state, 1320, stream_count);
    const uint64_t offset = stream_start + stream_index * 368;
    const size_t owner = offset + 8;
    put64(state, owner, conn_index);

    const uint64_t guard = UINT64_C(0x8172635445362718);
    uint64_t result[3] = {guard, UINT64_MAX, guard};
    const uint64_t status = test_stream_conn(state, &offset, &result[1]);
    const int ok = status == 0 && result[1] == conn_start + conn_index * 1680 &&
                   result[0] == guard && result[2] == guard &&
                   offset == stream_start + stream_index * 368;
    /* Preserve the initialized header/owner and the surrounding zero bytes. */
    uint64_t observed_owner;
    memcpy(&observed_owner, state + owner, sizeof(observed_owner));
    const int owner_unchanged = observed_owner == conn_index && state[owner - 1] == 0 &&
                                state[owner + 8] == 0;
    free(state);
    return ok && owner_unchanged;
}

int main(void)
{
    if (!check(1, 1, 0, 0, 0) || !check(4, 5, 0, 3, 64) ||
        !check(5, 4, 3, 0, 0) || !check(11, 9, 4, 7, 24) ||
        !check(65536, 3, 2, 65535, 8) || !check(2, 1048576, 1048575, 1, 16)) {
        fputs("stream connection pointer ABI vector failed\n", stderr);
        return 1;
    }
    puts("stream connection pointer ABI vectors passed");
    return 0;
}
