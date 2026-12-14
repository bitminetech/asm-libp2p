#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_libp2p_on_app_score(void *state, const uint64_t score[2]);

enum {
    TABLE_BASE = 2048,
    TABLE_COUNT = 4,
    RECORD_SIZE = 184,
    SCORE_FIELD = 120,
    STATE_SIZE = TABLE_BASE + TABLE_COUNT * RECORD_SIZE
};

static void store(unsigned char *address, uint64_t bits) {
    memcpy(address, &bits, sizeof bits);
}

int main(void) {
    _Alignas(8) unsigned char state[STATE_SIZE];
    unsigned char expected[STATE_SIZE];
    static const uint64_t bits[] = {
        UINT64_C(0), UINT64_C(0x8000000000000000), UINT64_C(0x3ff0000000000000),
        UINT64_C(0xbff0000000000000), UINT64_C(0x0000000000000001),
        UINT64_C(0x7ff0000000000000), UINT64_C(0xfff0000000000000),
        UINT64_C(0x7ff0123456789abc), UINT64_C(0xfff8123456789abc), UINT64_MAX,
    };
    static const struct {
        uint64_t handle;
        int hit;
    } cases[] = {
        {UINT64_C(0x0000000300000000), 0},
        {UINT64_C(0x0000000500000001), 1},
        {UINT64_C(0x0000000400000001), -1},
        {UINT64_C(0x0000000500000002), -1},
        {UINT64_C(0x0000000500000003), -1},
        {UINT64_C(0x0000000500000004), -1},
        {UINT64_MAX, -1},
    };
    unsigned passed = 0;
    for (unsigned i = 0; i < sizeof cases / sizeof *cases; ++i) {
        for (unsigned j = 0; j < sizeof bits / sizeof *bits; ++j) {
            memset(state, 0xa5, sizeof state);
            store(state + 1328, TABLE_BASE);
            store(state + 1336, TABLE_COUNT);
            store(state + TABLE_BASE, UINT64_C(0x0000000100000003));
            store(state + TABLE_BASE + RECORD_SIZE, UINT64_C(0x0000000100000005));
            store(state + TABLE_BASE + 2 * RECORD_SIZE, UINT64_C(0x0000000200000005));
            store(state + TABLE_BASE + 3 * RECORD_SIZE, UINT64_C(0x0000000000000005));
            memcpy(expected, state, sizeof state);
            if (cases[i].hit >= 0)
                store(expected + TABLE_BASE + cases[i].hit * RECORD_SIZE + SCORE_FIELD, bits[j]);
            uint64_t input[] = {cases[i].handle, bits[j]};
            if (test_libp2p_on_app_score(state, input) != 0 ||
                memcmp(state, expected, sizeof state) != 0 ||
                input[0] != cases[i].handle || input[1] != bits[j]) {
                fprintf(stderr, "on_app_score vector %u:%u failed\n", i, j);
                return 1;
            }
            ++passed;
        }
    }
    printf("APP_SCORE direct vectors: %u passed\n", passed);
    return 0;
}
