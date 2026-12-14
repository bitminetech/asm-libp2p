#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_mux_rst(void *, const void *);

static int check(uint64_t count, uint64_t reset, uint8_t pattern)
{
    _Alignas(16) uint8_t state[64], expected[64];
    uint64_t input[3] = {UINT64_MAX, reset, ~reset};
    uint64_t original[3];
    memcpy(original, input, sizeof(input));
    for (size_t i = 0; i < sizeof(state); i++)
        state[i] = (uint8_t)(pattern + 37 * i);
    memcpy(state + 16, &count, sizeof(count));
    memcpy(expected, state, sizeof(state));
    if (count < 6) {
        uint64_t updated = count + 1;
        uint32_t id = (uint32_t)reset;
        memcpy(expected + 16, &updated, sizeof(updated));
        memcpy(expected + 24 + 4 * count, &id, sizeof(id));
    }
    uint64_t status = test_mux_rst(state + 16, &input[1]);
    return status == 0 && memcmp(expected, state, sizeof(state)) == 0 &&
        memcmp(original, input, sizeof(input)) == 0;
}

int main(void)
{
    static const uint64_t counts[] = {0, 1, 2, 3, 4, 5, 6, 7, UINT32_MAX,
        UINT64_C(1) << 32, UINT64_C(1) << 63, UINT64_MAX};
    static const uint64_t words[] = {0, 1, 7, UINT32_MAX, UINT64_C(0x80000000),
        UINT64_C(0xffffffff00000000), UINT64_C(0xff00ff0012345678), UINT64_MAX};
    unsigned int vectors = 0;
    for (size_t i = 0; i < sizeof(counts) / sizeof(counts[0]); ++i)
        for (size_t j = 0; j < sizeof(words) / sizeof(words[0]); ++j)
            for (unsigned int k = 0; k < 256; ++k) {
                if (!check(counts[i], words[j], (uint8_t)k)) {
                    fprintf(stderr, "mux-rst failed at count %" PRIu64 ", word %" PRIx64 ", pattern %u\n",
                            counts[i], words[j], k);
                    return 1;
                }
                ++vectors;
            }
    printf("mux-rst passed %u vectors\n", vectors);
    return 0;
}
