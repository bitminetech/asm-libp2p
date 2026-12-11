#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_params(const unsigned char *state, const uint64_t *topic,
                                    uint64_t *result);

static void put64(unsigned char *state, size_t offset, uint64_t value)
{
    memcpy(state + offset, &value, sizeof(value));
}

static int check(size_t count, uint64_t index, size_t gap)
{
    const size_t table = 2008 + gap;
    const size_t extent = table + count * 456;
    const size_t slot = table + index * 456;
    const uint64_t canary = UINT64_C(0x8172635445362718);
    unsigned char *state = calloc(1, extent);
    unsigned char *before = malloc(extent);
    if (!state || !before) {
        free(state);
        free(before);
        return 0;
    }
    put64(state, 0, extent);
    put64(state, 1344, table);
    put64(state, 1352, count);
    memset(state + slot + 320, 0xa5, 136);
    int ok = 1;
    for (unsigned mask = 0; mask < 8; ++mask) {
        /* High bits of each guard are significant only for full-width nonzero tests. */
        put64(state, slot, mask & 1 ? UINT64_C(1) << 41 : 0);
        put64(state, slot + 8, UINT64_C(0x8000000000000005) | (mask & 2));
        put64(state, 920, mask & 4 ? UINT64_C(1) << 57 : 0);
        memcpy(before, state, extent);
        uint64_t input[3] = {canary, index, canary};
        uint64_t result[3] = {canary, UINT64_MAX, canary};
        const uint64_t status = test_params(state, &input[1], &result[1]);
        ok &= status == 0 && result[1] == (mask == 7 ? slot + 320 : 0) &&
              result[0] == canary && result[2] == canary && input[0] == canary &&
              input[1] == index && input[2] == canary && memcmp(before, state, extent) == 0;
    }
    free(before);
    free(state);
    return ok;
}

int main(void)
{
    if (!check(1, 0, 0) || !check(7, 3, 24) || !check(4096, 4095, 128)) {
        fputs("scoring parameter pointer ABI vector failed\n", stderr);
        return 1;
    }
    puts("scoring parameter pointer ABI vectors passed");
    return 0;
}
