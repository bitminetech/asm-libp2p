#include <stdint.h>
#include <string.h>
#include <stdio.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_der_decode(const unsigned char *, const uint64_t *, uint64_t *, unsigned char *);

static unsigned scalar(unsigned char *src, unsigned skip, unsigned mode, unsigned char *dst) {
    const unsigned char first[] = {2, 1, 127, 128, 129, 239, 254, 255};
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
    for (unsigned i = 0; i < 32; ++i) {
        for (unsigned j = 0; j < 32; ++j) {
            for (unsigned k = 0; k < 8; ++k) {
                _Alignas(8) unsigned char src[80], before[80], out[80], expected[80], raw[64];
                memset(src, 0xcc, sizeof src);
                unsigned r = scalar(raw, i, k, src+2);
                unsigned s = scalar(raw+32, j, (k*5+i+j+2)%8, src+2+r);
                src[0] = 48;
                src[1] = (unsigned char)(r+s);
                unsigned count = 2+r+s;
                for (unsigned mode = 0; mode < 8; ++mode) {
                    uint64_t found[] = {11, 5, 23};
                    uint64_t bounds[] = {count, mode == 1 ? 7 : 8, mode == 2 ? 63 : 64};
                    unsigned char tag = src[2+r];
                    if (mode == 3) src[2+r] = 3;
                    if (mode == 4) src[2] = 4;
                    if (mode == 5) bounds[0]--;
                    if (mode == 6) { bounds[0]++; src[1]++; }
                    if (mode == 7) src[0] = 49;
                    uint64_t status = mode == 1 || mode == 2;
                    uint64_t original[3];
                    memcpy(original, bounds, sizeof bounds);
                    memcpy(before, src, sizeof src);
                    memset(expected, 0xa5, sizeof expected);
                    memcpy(out, expected, sizeof out);
                    unsigned keep = mode == 0 || (mode == 6 && count < 72) ? 64 : mode == 3 ? 32 : 0;
                    memcpy(expected+8, raw, keep);
                    if (test_der_decode(src, bounds, found+1, out+8) != status ||
                        found[1] != (status ? 5 : mode == 0) || found[0] != 11 || found[2] != 23 ||
                        memcmp(out, expected, sizeof out) || memcmp(before, src, sizeof src) ||
                        memcmp(original, bounds, sizeof bounds)) {
                        fprintf(stderr, "DER decode mismatch %u %u %u mode %u\n", i,j,k,mode);
                        return 1;
                    }
                    src[0] = 48;
                    src[1] = (unsigned char)(r+s);
                    src[2] = 2;
                    src[2+r] = tag;
                    ++cases;
                }
            }
        }
    }
    printf("DER decode passed %u cases\n", cases);
    return cases == 65536 ? 0 : 1;
}
