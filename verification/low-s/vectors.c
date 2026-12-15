#include <stdint.h>
#include <string.h>
#include <stdio.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_low_s(unsigned char *);

static const unsigned char order[32] = {
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
    0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41
};

int main(void) {
    unsigned char half[32];
    for (unsigned i = 0; i < 32; i++)
        half[i] = (order[i] >> 1) | (i ? (order[i-1] & 1) << 7 : 0);
    unsigned cases = 0;
    for (unsigned seed = 0; seed < 4; ++seed) {
        for (unsigned pos = 0; pos < 32; ++pos) {
            for (unsigned val = 0; val < 256; ++val) {
                _Alignas(8) unsigned char actual[48], expected[48];
                memset(actual, 0xa5, sizeof actual);
                unsigned char *s = actual + 8;
                if (seed < 2) memset(s, seed ? 255 : 0, 32);
                else memcpy(s, seed == 2 ? half : order, 32);
                s[pos] = val;
                memcpy(expected, actual, sizeof expected);
                uint64_t status = !memcmp(s, (unsigned char[32]){0}, 32) ||
                                  memcmp(s, order, 32) >= 0 ? 6 : 0;
                if (!status && memcmp(s, half, 32) > 0) {
                    int borrow = 0;
                    for (int k = 31; k >= 0; k--) {
                        int d = order[k] - s[k] - borrow;
                        borrow = d < 0;
                        expected[8+k] = (unsigned char)d;
                    }
                }
                if (test_low_s(s) != status || memcmp(actual, expected, sizeof actual)) {
                    fprintf(stderr, "low s mismatch %u %u %u\n", seed, pos, val);
                    return 1;
                }
                ++cases;
            }
        }
    }
    printf("Scalar normalization passed %u cases\n", cases);
    return cases == 32768 ? 0 : 1;
}
