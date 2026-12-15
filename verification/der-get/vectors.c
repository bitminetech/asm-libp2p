#include <stdint.h>
#include <string.h>
#include <stdio.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_der_get(const unsigned char *, const uint64_t *, uint64_t *, unsigned char *);

int main(void) {
    unsigned cases = 0;
    for (unsigned n = 0; n <= 35; ++n) {
        for (unsigned h = 0; h < 8; ++h) {
            for (unsigned mode = 0; mode < 16; ++mode) {
                const unsigned char heads[] = {0, 0, 0, 0, 1, 127, 128, 255};
                _Alignas(8) unsigned char src[56], before[56], dst[48], expected[48];
                uint64_t next[] = {71, 99, 87};
                unsigned start = mode % 7;
                unsigned count = start + n + 2;
                unsigned char *p = src + start;
                memset(src, 0x42, sizeof src);
                p[0] = mode == 6 ? 3 : 2;
                p[1] = mode == 7 ? 255 : (unsigned char)n;
                p[2] = heads[h];
                p[3] = (unsigned char)(h == 0 ? 0 : h == 1 ? 127 : h == 2 ? 128 : 255);
                for (unsigned i = 2; i < n; ++i) p[2 + i] = (unsigned char)(i * 41 + h + mode);
                if (mode == 1) --count;
                if (mode == 2) count = start;
                if (mode == 3) count = start + 1;
                if (mode == 4) count = start + 2;
                if (mode == 5) count += 4;
                uint64_t bounds[] = {count, mode == 8 ? UINT64_MAX : start,
                                     mode == 9 ? 7 : mode == 10 ? 0 : 8,
                                     mode == 11 ? 31 : mode == 12 ? 0 : 32};
                uint64_t saved[4];
                memcpy(saved, bounds, sizeof saved);
                memcpy(before, src, sizeof src);
                memset(dst, (unsigned char)(mode * 13 + h), sizeof dst);
                memcpy(expected, dst, sizeof dst);
                unsigned failed = mode >= 9 && mode <= 12;
                unsigned match = (mode == 0 || mode == 5 || mode >= 13) && n &&
                    ((p[2] != 0 && p[2] < 128 && n <= 32) ||
                     (p[2] == 0 && n >= 2 && p[3] >= 128 && n <= 33));
                uint64_t end = failed ? 99 : match ? start + n + 2 : 0;
                if (match) {
                    unsigned width = n == 33 ? 32 : n;
                    memset(expected + 8, 0, 32);
                    memcpy(expected + 40 - width, p + 2 + n - width, width);
                }
                if (test_der_get(src, bounds, next + 1, dst + 8) != failed ||
                    next[1] != end || next[0] != 71 || next[2] != 87 ||
                    memcmp(dst, expected, sizeof dst) || memcmp(src, before, sizeof src) ||
                    memcmp(saved, bounds, sizeof saved)) {
                    fprintf(stderr, "DER integer reader mismatch n %u h %u mode %u\n", n, h, mode);
                    return 1;
                }
                ++cases;
            }
        }
    }
    printf("DER integer reader passed %u cases\n", cases);
    return cases == 4608 ? 0 : 1;
}
