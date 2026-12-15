#include <stdint.h>
#include <string.h>
#include <stdio.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_topic_find(const void *, const void *, uint64_t *);

enum { SIZE = 456, BASE = 2048, ROWS = 4096 };
static uint64_t state[(BASE + SIZE * ROWS) / 8], before[(BASE + SIZE * ROWS) / 8];

static uint64_t digest(const unsigned char *p, size_t count) {
    uint64_t h = UINT64_C(14695981039346656037);
    while (count--) h = (h ^ *p++) * UINT64_C(1099511628211);
    return h;
}

int main(void) {
    unsigned cases = 0;
    for (unsigned len = 0; len <= 256; ++len) {
        uint64_t key[34], previous[34];
        memset(key, 0x7e, sizeof key);
        key[0] = len;
        unsigned char *name = (unsigned char *)(key + 2);
        for (unsigned j = 0; j < len; ++j) name[j] = (unsigned char)(len + j * 43);
        key[1] = digest(name, len);
        memcpy(previous, key, sizeof key);
        for (unsigned mode = 0; mode < 16; ++mode) {
            unsigned n = mode == 0 ? 0 : mode == 15 && len == 256 ? ROWS : 16;
            unsigned target = mode == 15 ? n - 1 : mode;
            state[1344 / 8] = BASE;
            state[1352 / 8] = n;
            uint64_t answer = UINT64_MAX;
            for (unsigned i = 0; i < n; ++i) {
                uint64_t *slot = state + (BASE + i * SIZE) / 8;
                slot[0] = i >= target ? mode != 14 : i % 4 != 0;
                slot[2] = len;
                slot[3] = key[1];
                unsigned char *stored = (unsigned char *)(slot + 4);
                memset(stored, 0xb7, 256);
                memcpy(stored, name, len);
                if (i < target && slot[0]) {
                    if (i % 4 == 1) slot[3] ^= UINT64_C(1) << ((len + mode) % 64);
                    else if (i % 4 == 2) slot[2] = 256 - (len == 256);
                    else if (len) stored[(len + mode + i) % len] ^= 1;
                    else slot[3] ^= 1;
                }
                if (slot[0] && slot[2] == len && slot[3] == key[1] &&
                    !memcmp(name, stored, len) && answer == UINT64_MAX) answer = i;
            }
            size_t span = BASE + n * SIZE;
            memcpy(before, state, span);
            uint64_t result[] = {42, 0xaaaa, 99};
            if (test_topic_find(state, key, result + 1) || result[1] != answer ||
                result[0] != 42 || result[2] != 99 || memcmp(before, state, span) ||
                memcmp(previous, key, sizeof key)) {
                fprintf(stderr, "topic lookup mismatch length %u mode %u\n", len, mode);
                return 1;
            }
            ++cases;
        }
    }
    printf("topic lookup passed %u cases\n", cases);
    return cases == 4112 ? 0 : 1;
}
