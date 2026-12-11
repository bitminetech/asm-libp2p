#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* The x86-64 core uses the System V argument registers on Windows too. */
#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern int test_peer_idx(const void *state, const uint64_t *offset, uint64_t *index);

static int lookup(uint64_t start, uint64_t count, uint64_t index)
{
    const uint64_t extent = start + count * UINT64_C(184);
    uint64_t *state = calloc(extent / sizeof(uint64_t), sizeof(uint64_t));
    if (!state)
        return 1;

    state[0] = extent;
    state[166] = start;
    state[167] = count;
    const uint64_t offset = start + index * UINT64_C(184);
    state[offset / 8] = UINT64_MAX;
    state[(offset + 176) / 8] = UINT64_C(0x123184789abcdef0);
    uint64_t input = offset;
    uint64_t guarded[] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};

    int status = test_peer_idx(state, &input, &guarded[1]);
    int failed = status || input != offset || guarded[1] != index ||
        guarded[0] != UINT64_MAX || guarded[2] != UINT64_MAX;
    for (uint64_t i = 0; i < extent / 8; ++i) {
        uint64_t original = 0;
        if (i == 0)
            original = extent;
        else if (i == 166)
            original = start;
        else if (i == 167)
            original = count;
        else if (i == offset / 8)
            original = UINT64_MAX;
        else if (i == (offset + 176) / 8)
            original = UINT64_C(0x123184789abcdef0);
        failed |= state[i] != original;
    }
    free(state);
    return failed;
}

int main(void)
{
    if (lookup(2008, 1, 0) || lookup(4096, 8, 3) || lookup(2048, 65535, 65534)) {
        fputs("peer offset index pointer ABI vectors failed\n", stderr);
        return 1;
    }
    puts("peer offset index pointer ABI vectors passed");
    return 0;
}
