#include <stdint.h>
#include <string.h>
#include <stdio.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_der_int(const unsigned char *, unsigned char *, uint64_t *);

int main(void) {
    unsigned cases = 0;
    for (unsigned skip = 0; skip < 32; ++skip) {
        for (unsigned head = 0; head <= 255; ++head) {
            unsigned char src[32] = {0}, before[32], out[37], expected[37];
            uint64_t written[3] = {19, UINT64_MAX, 53};
            src[skip] = (unsigned char)head;
            for (unsigned j = skip + 1; j < 32; ++j)
                src[j] = (unsigned char)(j * 41 + head + skip);
            memcpy(before, src, sizeof src);
            unsigned pos = 0;
            while (pos < 31 && !src[pos]) ++pos;
            unsigned pad = src[pos] >> 7;
            unsigned length = 32 - pos + pad;
            memset(expected, (unsigned char)(skip ^ head), sizeof expected);
            memcpy(out, expected, sizeof out);
            expected[1] = 2;
            expected[2] = (unsigned char)length;
            if (pad) expected[3] = 0;
            memcpy(expected + 3 + pad, src + pos, 32 - pos);
            if (test_der_int(src, out + 1, written + 1) || written[1] != length + 2 ||
                written[0] != 19 || written[2] != 53 || memcmp(out, expected, sizeof out) ||
                memcmp(src, before, sizeof src)) {
                fprintf(stderr, "DER integer mismatch skip %u head %u\n", skip, head);
                return 1;
            }
            ++cases;
        }
    }
    printf("DER integer passed %u cases\n", cases);
    return cases == 8192 ? 0 : 1;
}
