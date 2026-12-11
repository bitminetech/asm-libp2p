#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* The x86-64 core uses the System V argument registers on Windows too. */
#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern int test_stream_at(const void *state, const uint64_t *index, uint64_t *offset);

static int lookup(uint64_t start, uint64_t count, uint64_t index)
{
    const uint64_t extent = start + count * UINT64_C(368);
    uint64_t *state = calloc(extent / sizeof(uint64_t), sizeof(uint64_t));
    if (!state)
        return 1;

    state[0] = extent;
    state[164] = start;
    state[165] = count;
    const uint64_t expected = start + index * UINT64_C(368);
    state[expected / 8] = UINT64_MAX;
    state[(expected + 360) / 8] = UINT64_C(0x123368789abcdef0);
    uint64_t input = index;
    uint64_t guarded[] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};

    int status = test_stream_at(state, &input, &guarded[1]);
    int failed = status || input != index || guarded[1] != expected ||
        guarded[0] != UINT64_MAX || guarded[2] != UINT64_MAX;
    for (uint64_t i = 0; i < extent / 8; ++i) {
        uint64_t original = 0;
        if (i == 0)
            original = extent;
        else if (i == 164)
            original = start;
        else if (i == 165)
            original = count;
        else if (i == expected / 8)
            original = UINT64_MAX;
        else if (i == (expected + 360) / 8)
            original = UINT64_C(0x123368789abcdef0);
        failed |= state[i] != original;
    }
    free(state);
    return failed;
}

int main(void)
{
    if (lookup(2008, 1, 0) || lookup(4096, 8, 3) || lookup(2048, 1048576, 1048575)) {
        fputs("stream table lookup pointer ABI vectors failed\n", stderr);
        return 1;
    }
    puts("stream table lookup pointer ABI vectors passed");
    return 0;
}
