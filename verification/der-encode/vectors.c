#include <stdint.h>
#include <string.h>
#include <stdio.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_der_encode(const unsigned char *, unsigned char *, uint64_t *);

static unsigned scalar(unsigned char *src, unsigned skip, unsigned mode, unsigned char *dst) {
    const unsigned char first[] = {0, 1, 127, 128, 129, 239, 254, 255};
    memset(src, 0, 32);
    src[skip] = first[mode];
    for (unsigned i = skip + 1; i < 32; i++)
        src[i] = (unsigned char)(i * 41 + mode + skip);
    unsigned pos = 0;
    while (pos < 31 && !src[pos]) pos++;
    unsigned pad = src[pos] >> 7;
    dst[0] = 2;
    dst[1] = (unsigned char)(32 - pos + pad);
    if (pad) dst[2] = 0;
    memcpy(dst + 2 + pad, src + pos, 32 - pos);
    return 2 + dst[1];
}

int main(void) {
    unsigned cases = 0;
    for (unsigned i = 0; i < 32; i++) {
        for (unsigned j = 0; j < 32; j++) {
            for (unsigned k = 0; k < 8; k++) {
                unsigned char src[64], before[64], out[74], expected[74];
                uint64_t written[3] = {19, UINT64_MAX, 53};
                memset(expected, (unsigned char)(i + 11*j + k), sizeof expected);
                memcpy(out, expected, sizeof out);
                unsigned r = scalar(src, i, k, expected + 3);
                unsigned s = scalar(src+32, j, (k * 5 + i + j + 2) % 8, expected + 3 + r);
                memcpy(before, src, sizeof src);
                expected[1] = 0x30;
                expected[2] = (unsigned char)(r + s);
                if (test_der_encode(src, out + 1, written + 1) || written[1] != r+s+2 ||
                    written[0] != 19 || written[2] != 53 || memcmp(out, expected, sizeof out) ||
                    memcmp(src, before, sizeof src)) {
                    fprintf(stderr, "DER signature mismatch i %u j %u mode %u\n", i, j, k);
                    return 1;
                }
                ++cases;
            }
        }
    }
    printf("DER signature passed %u cases\n", cases);
    return cases == 8192 ? 0 : 1;
}
