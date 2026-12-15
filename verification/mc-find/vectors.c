#include <stdint.h>
#include <string.h>
#include <stdio.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_mc_find(const void *, const void *, uint64_t *);

enum { BASE = 2048, ROWS = 64, MAX_STRIDE = 16464, WORDS = (BASE + (MAX_STRIDE + 8) * ROWS) / 8 };
static uint64_t state[WORDS], before[WORDS];

static uint64_t digest(const unsigned char *p, size_t count) {
    uint64_t h = UINT64_C(14695981039346656037);
    while (count--) h = (h ^ *p++) * UINT64_C(1099511628211);
    return h;
}

int main(void) {
    unsigned cases = 0;
    for (unsigned len = 0; len <= 32; ++len) {
        for (unsigned mode = 0; mode < 256; ++mode) {
            unsigned peers = mode == 255 ? 65535 : mode * 257 + 1;
            unsigned stride = 80 + 8 * ((peers + 31) / 32);
            unsigned n = mode % 65, slots = 2 * ROWS;
            unsigned target = mode % 4 == 0 ? n : mode % 4 == 1 && n ? n - 1 : n / 2;
            uint64_t request[10] = {BASE + ROWS * stride, slots, BASE, stride, 0, len};
            unsigned char *key = (unsigned char *)(request + 6);
            for (unsigned j = 0; j < len; ++j) key[j] = (unsigned char)(mode + 43 * j);
            request[4] = digest(key, len) % slots;
            uint64_t previous[10];
            memcpy(previous, request, sizeof request);
            memset(state, 0, sizeof state);
            uint64_t answer = 0;
            for (unsigned i = 0; i < n; ++i) {
                uint32_t row = (mode + i * 23) % ROWS, used = row + 1;
                unsigned pos = (unsigned)(request[4] + i) % slots;
                memcpy((unsigned char *)state + request[0] + pos * 4, &used, sizeof used);
                uint64_t *entry = state + (BASE + row * stride) / 8;
                entry[0] = len;
                unsigned char *stored = (unsigned char *)(entry + 1);
                memset(stored, 0x7e, 32);
                memcpy(stored, key, len);
                if (i < target) {
                    if (!len || i % 3 == 0) entry[0] = (len + 1) % 33;
                    else stored[(i + mode) % len] ^= 1;
                } else if (i == target) answer = BASE + row * stride;
            }
            memcpy(before, state, sizeof state);
            uint64_t result[] = {42, 0xaaaa, 99};
            if (test_mc_find(state, request, result + 1) || result[1] != answer ||
                result[0] != 42 || result[2] != 99 || memcmp(before, state, sizeof state) ||
                memcmp(previous, request, sizeof request)) {
                fprintf(stderr, "message cache lookup mismatch length %u mode %u\n", len, mode);
                return 1;
            }
            ++cases;
        }
    }
    printf("message cache lookup passed %u cases\n", cases);
    return cases == 8448 ? 0 : 1;
}
