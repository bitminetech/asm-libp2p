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

extern CORE_ABI uint64_t test_stream_find_proto(const uint64_t *, const uint64_t *, uint64_t *);

static uint8_t payload(unsigned j) { return (uint8_t)(32 + (j * 197) % 224); }

static int check(unsigned skip, unsigned length, unsigned count, unsigned mode)
{
    const uint64_t guard = UINT64_C(0xb138df76390af554);
    uint64_t state[251 + 64 * 17], message[19], output[] = {guard, guard, guard};
    uint64_t shadow[sizeof state / sizeof *state], original[19];
    memset(state, 0xa5, sizeof state);
    memset(message, 0x5a, sizeof message);
    state[1448 / 8] = 2008;
    state[1456 / 8] = count;
    message[0] = skip + length + 1;
    message[1] = skip;
    uint8_t *bytes = (uint8_t *)(message + 2) + skip;
    for (unsigned j = 0; j < length; ++j) bytes[j] = payload(j);
    bytes[length] = 10;
    unsigned n = length > 128 ? 128 : (length ? length : 1);
    unsigned different = mode == 0 ? n - 1 : (mode == 1 ? 0 : n / 2);
    for (unsigned row = 0; row < count; ++row) {
        uint64_t *entry = state + 251 + row * 17;
        entry[0] = n;
        uint8_t *name = (uint8_t *)(entry + 1);
        for (unsigned j = 0; j < n; ++j) name[j] = payload(j);
        if (mode != 3 && !(mode == 1 && row == count - 1) && !(mode == 2 && row == count / 2))
            name[different] ^= 1;
    }
    uint64_t expected = UINT64_MAX;
    if (count && mode && length == n)
        expected = mode == 1 ? count - 1 : (mode == 2 ? count / 2 : 0);
    memcpy(shadow, state, sizeof state);
    memcpy(original, message, sizeof message);
    uint64_t status = test_stream_find_proto(state, message, output + 1);
    return !status && output[0] == guard && output[1] == expected && output[2] == guard &&
           !memcmp(shadow, state, sizeof state) && !memcmp(original, message, sizeof message);
}

int main(void)
{
    unsigned vectors = 0;
    const unsigned skips[] = {0, 1, 2, 7}, counts[] = {0, 1, 3, 64};
    for (unsigned i = 0; i < 4; ++i)
        for (unsigned n = 0; n + skips[i] < 136; ++n)
            for (unsigned j = 0; j < 4; ++j)
                for (unsigned m = 0; m < 4; ++m) {
                    if (!check(skips[i], n, counts[j], m)) {
                        fprintf(stderr, "lookup failed for skip=%u length=%u rows=%u mode=%u\n",
                                skips[i], n, counts[j], m);
                        return EXIT_FAILURE;
                    }
                    ++vectors;
                }
    printf("stream protocol lookup passed %u vectors\n", vectors);
    return vectors == 8544 ? EXIT_SUCCESS : EXIT_FAILURE;
}
