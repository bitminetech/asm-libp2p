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

CORE_ABI uint64_t test_qstream_of(const void *state, const uint64_t *handle, uint64_t *offset);

enum { START = 2048, STRIDE = 368, STATE_START = 1312, STATE_COUNT = 1320,
       STATE_MAP = 1488, USED = 4, ID = 16, MAX_STREAMS = 1048576 };

static void put64(void *address, uint64_t value)
{
    memcpy(address, &value, sizeof(value));
}

static void put32(void *address, uint32_t value)
{
    memcpy(address, &value, sizeof(value));
}

static int check(unsigned char *state, unsigned char *snapshot, uint32_t count,
                 uint64_t handle, uint32_t index, uint32_t live, uint64_t id)
{
    const uint32_t key = (uint32_t)handle;
    const size_t map = START + (size_t)STRIDE * count;
    const size_t bytes = map + (size_t)4 * count;
    const size_t record = START + (size_t)STRIDE * (index < count ? index : 0);
    const uint64_t expected = key < count && index < count && live && id == handle ? record : 0;
    uint64_t input[] = {UINT64_C(0x55), handle, UINT64_C(0xaa)};
    uint64_t output[] = {UINT64_C(0x33), UINT64_MAX, UINT64_C(0xcc)};
    if (snapshot)
        memset(state, 0x5a, bytes);
    put64(state + STATE_START, START);
    put64(state + STATE_COUNT, count);
    put64(state + STATE_MAP, map);
    if (key < count)
        put32(state + map + (size_t)4 * key, index);
    if (index < count) {
        put32(state + record + USED, live);
        put64(state + record + ID, id);
    }
    if (snapshot)
        memcpy(snapshot, state, bytes);
    const uint64_t status = test_qstream_of(state, input + 1, output + 1);
    if (status || output[1] != expected || output[0] != 0x33 || output[2] != 0xcc ||
        input[0] != 0x55 || input[1] != handle || input[2] != 0xaa ||
        (snapshot && memcmp(snapshot, state, bytes))) {
        fprintf(stderr, "qstream_of count=%" PRIu32 " index=%" PRIu32 " handle=%" PRIx64
                " status=%" PRIu64 " offset=%" PRIu64 " expected=%" PRIu64 "\n",
                count, index, handle, status, output[1], expected);
        return 1;
    }
    return 0;
}

int main(void)
{
    const size_t small = START + 32 * (STRIDE + 4);
    unsigned char *state = malloc(small);
    unsigned char *snapshot = malloc(small);
    if (!state || !snapshot)
        return 1;
    for (uint32_t count = 0; count <= 32; ++count)
        for (uint32_t key = 0; key <= count + 1; ++key)
            for (uint32_t index = 0; index <= count + 1; ++index) {
                const uint64_t handle = UINT64_C(0xfeed000000000000) | key;
                if (check(state, snapshot, count, handle, index, 1, handle) ||
                    check(state, snapshot, count, handle, index, 0, handle) ||
                    check(state, snapshot, count, handle, index, UINT32_MAX, key))
                    return 1;
            }
    free(snapshot);
    free(state);

    const size_t large = START + MAX_STREAMS * (STRIDE + 4);
    state = calloc(large, 1);
    if (!state)
        return 1;
    if (check(state, NULL, MAX_STREAMS, UINT64_MAX, 0, 1, UINT64_MAX) ||
        check(state, NULL, MAX_STREAMS, MAX_STREAMS, 0, 1, MAX_STREAMS) ||
        check(state, NULL, MAX_STREAMS, MAX_STREAMS - 1, MAX_STREAMS, 1, MAX_STREAMS - 1) ||
        check(state, NULL, MAX_STREAMS, MAX_STREAMS - 1, MAX_STREAMS - 1, 1, MAX_STREAMS - 1) ||
        check(state, NULL, MAX_STREAMS, 0, MAX_STREAMS - 1, 3, 0) ||
        check(state, NULL, MAX_STREAMS, 0, UINT32_MAX, 1, 0))
        return 1;
    free(state);
    puts("qstream_of pointer ABI vectors passed");
    return 0;
}
