#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

CORE_ABI uint64_t test_libp2p_q_acked(const uint64_t *ack, void *state);
CORE_ABI uint64_t test_libp2p_q_acked_dispatch(const void *action, void *state);

enum { START = 2048, STREAMS = 4, STRIDE = 368, MAP = START + STREAMS * STRIDE,
       ACTION = MAP + STREAMS * 4, BYTES = ACTION + 32, STATE_START = 1312, STATE_COUNT = 1320,
       STATE_MAP = 1488, USED = 4, ID = 16, FLIGHT = 360 };

struct vector {
    uint32_t key;
    uint32_t index;
    uint32_t live;
    int same_id;
    uint64_t flight;
    uint64_t count;
    uint64_t result;
};

static void put64(unsigned char *p, uint64_t v) { memcpy(p, &v, sizeof(v)); }
static void put32(unsigned char *p, uint32_t v) { memcpy(p, &v, sizeof(v)); }

static int check(unsigned index, struct vector v, int dispatch)
{
    const uint64_t handle = UINT64_C(0xfedcba9800000000) | v.key;
    const size_t record = START + STRIDE * (v.index < STREAMS ? v.index : 0);
    const int hit = v.key < STREAMS && v.index < STREAMS && v.live && v.same_id;
    _Alignas(8) unsigned char storage[BYTES + 16];
    unsigned char expected[sizeof(storage)];
    unsigned char *state = storage + 8;
    uint64_t ack[] = { 0x11111111, handle, v.count, 0x22222222 };
    const uint64_t action[] = { 32, 10, handle, v.count };
    const uint64_t initial_ack[] = { 0x11111111, handle, v.count, 0x22222222 };

    memset(storage, 0x57, sizeof(storage));
    put64(state, BYTES);
    put64(state + STATE_START, START);
    put64(state + STATE_COUNT, STREAMS);
    put64(state + STATE_MAP, MAP);
    if (v.key < STREAMS)
        put32(state + MAP + 4 * v.key, v.index);
    put32(state + record + USED, v.live);
    put64(state + record + ID, v.same_id ? handle : handle ^ (UINT64_C(1) << 32));
    put64(state + record + FLIGHT, v.flight);
    memcpy(state + ACTION, action, sizeof(action));
    memcpy(expected, storage, sizeof(storage));
    if (hit)
        put64(expected + 8 + record + FLIGHT, v.result);

    const uint64_t status = dispatch ? test_libp2p_q_acked_dispatch(state + ACTION, state)
                                     : test_libp2p_q_acked(ack + 1, state);
    if (status || memcmp(storage, expected, sizeof(storage)) ||
        memcmp(ack, initial_ack, sizeof(ack))) {
        fprintf(stderr, "q_acked vector %u dispatch=%d status=%" PRIu64 "\n", index, dispatch, status);
        return 1;
    }
    return 0;
}

int main(void)
{
    const struct vector vectors[] = {
        {0, 2, 1, 1, 100, 20, 80},
        {1, 0, 1, 1, 100, 100, 0},
        {2, 3, 1, 1, 100, 101, 0},
        {3, 1, 1, 1, 9, 0, 9},
        {1, 0, 1, 1, 0, 1, 0},
        {3, 1, 1, 1, 0, 0, 0},
        {2, 1, UINT32_MAX, 1, UINT64_MAX, 0, UINT64_MAX},
        {2, 1, UINT32_MAX, 1, UINT64_MAX, 1, UINT64_MAX - 1},
        {0, 2, 1, 1, UINT64_MAX, UINT64_MAX, 0},
        {0, 2, 1, 1, UINT64_C(1) << 63, (UINT64_C(1) << 63) - 1, 1},
        {0, 2, 1, 1, (UINT64_C(1) << 63) - 1, UINT64_C(1) << 63, 0},
        {0, 2, 1, 1, 1, UINT64_MAX, 0},
        {4, 0, 1, 1, 100, 20, 0},
        {UINT32_MAX, 0, 1, 1, 100, 20, 0},
        {0, 4, 1, 1, 100, 20, 0},
        {0, UINT32_MAX, 1, 1, 100, 20, 0},
        {0, 2, 0, 1, 100, 20, 0},
        {0, 2, 1, 0, 100, 20, 0},
    };
    for (unsigned i = 0; i < sizeof vectors / sizeof *vectors; ++i)
        if (check(i, vectors[i], 0) || check(i, vectors[i], 1))
            return 1;
    printf("PASS q_acked (%zu vectors at each of two entries)\n", sizeof vectors / sizeof *vectors);
    return 0;
}
