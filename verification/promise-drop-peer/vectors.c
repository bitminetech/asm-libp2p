#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern uint64_t CORE_ABI test_promise_drop_peer(void *state, const uint64_t *peer);

enum {
    PROMISE_OFFSET_FIELD = 1440,
    RECORD_BYTES = 56,
    RECORDS = 1024,
    MAXIMUM_TABLE_OFFSET = 2176,
    BUFFER_BYTES = 16 + MAXIMUM_TABLE_OFFSET + RECORD_BYTES * RECORDS + 16
};

static unsigned char actual[BUFFER_BYTES] __attribute__((aligned(8)));
static unsigned char expected[BUFFER_BYTES] __attribute__((aligned(8)));

static void put_word(unsigned char *at, uint64_t word)
{
    for (size_t n = 0; n < 8; ++n)
        at[n] = (unsigned char)(word >> (8 * n));
}

static int matches(size_t row, unsigned scenario)
{
    switch (scenario) {
        case 0: return 0;
        case 1: return 1;
        case 2: return row == 0 || row == RECORDS - 1 || row % 17 == 3;
        case 3: return row == 0;
        default: return row == RECORDS - 1;
    }
}

int main(void)
{
    const uint64_t keys[] = {0, UINT64_C(0x10000002c), UINT64_MAX};
    for (size_t p = 0; p < sizeof(keys) / sizeof(keys[0]); ++p) {
        for (unsigned scenario = 0; scenario < 5; ++scenario) {
            const uint64_t key = keys[p];
            const uint64_t table = 2048 + 32 * scenario;
            uint64_t query[] = {UINT64_C(0xcfc0b7b6), key, UINT64_C(0x54ff24b4)};
            const uint64_t query_shadow[] = {query[0], query[1], query[2]};
            unsigned char *const state = actual + 16;
            for (size_t byte = 0; byte < sizeof(actual); ++byte)
                actual[byte] = (unsigned char)(byte * 29 + p * 137 + scenario * 17);
            put_word(state + PROMISE_OFFSET_FIELD, table);
            for (size_t row = 0; row < RECORDS; ++row) {
                uint64_t other = row % 2 == 0 ? key ^ UINT64_C(0x100000000) : key ^ 1;
                if (p != 2 && row % 11 == 0)
                    other = UINT64_MAX;
                put_word(state + table + RECORD_BYTES * row, matches(row, scenario) ? key : other);
            }
            memcpy(expected, actual, sizeof(actual));
            for (size_t row = 0; row < RECORDS; ++row)
                if (matches(row, scenario))
                    put_word(expected + 16 + table + RECORD_BYTES * row, UINT64_MAX);
            if (test_promise_drop_peer(state, &query[1]) != 0 ||
                memcmp(actual, expected, sizeof(actual)) != 0 ||
                memcmp(query, query_shadow, sizeof(query)) != 0) {
                fprintf(stderr, "Promise drop vector failed for peer %" PRIu64 " scenario %u\n", key, scenario);
                return 1;
            }
        }
    }
    puts("Promise drop peer aligned-buffer vectors passed");
    return 0;
}
