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

extern CORE_ABI uint64_t test_on_topic_params(uint64_t *, const uint64_t *, uint64_t *);

enum { TABLE = 256, ROW = 57, MAX_ROWS = 4096 };
static uint64_t state[TABLE + ROW * MAX_ROWS + 4], expected[TABLE + ROW * MAX_ROWS + 4];

int main(void) {
    unsigned cases = 0;
    for (unsigned n = 0; n <= 256; ++n) {
        for (unsigned mode = 0; mode < 16; ++mode) {
            unsigned count = mode == 0 ? 0 : (n == 256 && mode >= 13 ? MAX_ROWS : 16);
            unsigned hit = mode == 15 ? count-1 : (mode >= 8 ? count : mode-1);
            unsigned hole = mode == 14 ? count : (mode == 13 ? count-1 : mode % 9);
            uint64_t key[55] = {n, UINT64_C(0xcbf29ce484222325)}, saved[55];
            for (unsigned j = 0; j < n; ++j) {
                unsigned char b = (unsigned char)(n + j*43);
                ((unsigned char *)(key+2))[j] = b;
                key[1] = (key[1] ^ b) * UINT64_C(0x100000001b3);
            }
            for (unsigned j = 38; j < 55; ++j)
                key[j] = UINT64_C(0x9000000000000000) ^ (n*1701 + j*27 + mode);
            memcpy(saved, key, sizeof key);
            size_t span = (TABLE + ROW * count + 4) * sizeof(uint64_t);
            memset(state, 0x59, span);
            state[168] = TABLE * 8;
            state[169] = count;
            for (unsigned i = 0; i < count; ++i) {
                uint64_t *row = state + TABLE + i*ROW;
                int same = i == hit || (i > hit && i % 3 == 0);
                row[0] = same || (i != hole && !(i > hole && i % 3 == 1));
                row[1] = (i * 37 + mode) & 7;
                memcpy(row+2, key, 272);
                if (!same) {
                    if (i % 3 == 0) row[2] = n == 256 ? 255 : 256;
                    else if (i % 3 == 1 || n == 0) row[3] ^= 1;
                    else ((unsigned char *)(row+4))[n-1] ^= 1;
                }
            }
            uint64_t want = UINT64_MAX, out[3] = {12, 23, 34};
            memcpy(expected, state, span);
            if (hit < count) want = hit;
            else if (hole < count) {
                want = hole;
                uint64_t *row = expected + TABLE + hole*ROW;
                memset(row, 0, ROW * 8);
                row[0] = 1;
                memcpy(row+2, key, 16+n);
            }
            if (want != UINT64_MAX) {
                uint64_t *row = expected + TABLE + want*ROW;
                row[1] |= 2;
                memcpy(row+40, key+38, 136);
            }
            if (test_on_topic_params(state, key, out+1) || out[1] != want || out[0] != 12 ||
                out[2] != 34 || memcmp(key, saved, sizeof key) || memcmp(state, expected, span)) {
                fprintf(stderr, "on-topic-params n=%u mode=%u got=%" PRIu64 " want=%" PRIu64 "\n",
                        n, mode, out[1], want);
                return 1;
            }
            ++cases;
        }
    }
    printf("on-topic-params: %u cases passed\n", cases);
    return 0;
}
