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

CORE_ABI uint64_t test_qstream_bind(void *state, const uint64_t *input);

enum { FIELD_ID = 16, STREAM_START = 2048, STRIDE = 368,
       STATE_START = 1312, STATE_COUNT = 1320, STATE_MAP = 1488,
       MAX_STREAMS = 1048576 };

static void put64(void *address, uint64_t value)
{
    memcpy(address, &value, sizeof(value));
}

static uint64_t get64(const void *address)
{
    uint64_t value;
    memcpy(&value, address, sizeof(value));
    return value;
}

static uint32_t get32(const void *address)
{
    uint32_t value;
    memcpy(&value, address, sizeof(value));
    return value;
}

static int check(unsigned char *state, unsigned char *expected, uint32_t count,
                 uint32_t index, uint64_t handle)
{
    const uint32_t key = (uint32_t)handle;
    const uint64_t slot = STREAM_START + (uint64_t)index * STRIDE;
    const uint64_t map = STREAM_START + (uint64_t)count * STRIDE + 16;
    const uint64_t mapword = map + UINT64_C(4) * (key < count ? key : count);
    const size_t size = map + UINT64_C(4) * count + 16;
    uint64_t input[] = {UINT64_C(0x55), handle, slot, UINT64_C(0xaa)};
    if (expected)
        memset(state, 0xa5, size);
    put64(state + STATE_START, STREAM_START);
    put64(state + STATE_COUNT, count);
    put64(state + STATE_MAP, map);
    memset(state + slot + FIELD_ID - 8, 0xa5, 24);
    memset(state + mapword - 4, 0xa5, 12);
    if (expected) {
        memcpy(expected, state, size);
        put64(expected + slot + FIELD_ID, handle);
        if (key < count)
            memcpy(expected + mapword, &index, sizeof(index));
    }
    const uint64_t status = test_qstream_bind(state, input + 1);
    if (status || input[0] != 0x55 || input[1] != handle || input[2] != slot ||
        input[3] != 0xaa || get64(state + slot + FIELD_ID) != handle ||
        get64(state + slot + FIELD_ID - 8) != UINT64_C(0xa5a5a5a5a5a5a5a5) ||
        get64(state + slot + FIELD_ID + 8) != UINT64_C(0xa5a5a5a5a5a5a5a5) ||
        get32(state + mapword - 4) != UINT32_C(0xa5a5a5a5) ||
        get32(state + mapword + 4) != UINT32_C(0xa5a5a5a5) ||
        get32(state + mapword) != (key < count ? index : UINT32_C(0xa5a5a5a5)) ||
        (expected && memcmp(state, expected, size))) {
        fprintf(stderr, "qstream_bind count=%" PRIu32 " index=%" PRIu32
                " handle=%" PRIx64 " status=%" PRIu64 "\n", count, index, handle, status);
        return 1;
    }
    return 0;
}

int main(void)
{
    const size_t small_size = STREAM_START + 32 * (STRIDE + 4) + 32;
    unsigned char *state = calloc(small_size, 1);
    unsigned char *expected = malloc(small_size);
    if (!state || !expected)
        return 1;
    for (uint32_t count = 1; count <= 32; ++count)
        for (uint32_t index = 0; index < count; ++index)
            for (uint32_t key = 0; key <= count + 1; ++key)
                if (check(state, expected, count, index, key) ||
                    check(state, expected, count, index, UINT64_C(0xffffffff00000000) | key))
                    return 1;
    free(expected);
    free(state);
    const size_t full_size = STREAM_START + MAX_STREAMS * (STRIDE + 4) + 32;
    state = calloc(full_size, 1);
    if (!state)
        return 1;
    if (check(state, NULL, MAX_STREAMS, MAX_STREAMS - 1, UINT64_MAX) ||
        check(state, NULL, MAX_STREAMS, MAX_STREAMS - 1, MAX_STREAMS - 1) ||
        check(state, NULL, MAX_STREAMS, MAX_STREAMS - 1, MAX_STREAMS) ||
        check(state, NULL, MAX_STREAMS, MAX_STREAMS - 1, UINT64_C(0x8000000000000000)) ||
        check(state, NULL, MAX_STREAMS, 0, UINT64_C(0xffffffff000fffff)))
        return 1;
    free(state);
    puts("qstream_bind pointer ABI vectors passed");
    return 0;
}
