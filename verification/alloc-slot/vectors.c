#include <stdint.h>
#include <string.h>
#include <stdio.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_alloc_slot(const uint64_t *, void *, uint64_t *);

static uint64_t state[32 + 256 * 210], expected[32 + 256 * 210];

int main(void) {
    const unsigned strides[] = {96, 184, 368, 1680};
    unsigned cases = 0;
    for (unsigned k = 0; k < 4; ++k) {
        const unsigned stride = strides[k], words = stride / 8;
        for (unsigned slot = 0; slot <= 256; ++slot) {
            for (unsigned mode = 0; mode < 4; ++mode) {
                unsigned count = mode == 3 ? slot : 256;
                const unsigned off = (mode + 1) * 8;
                uint64_t request[] = {off, count, stride}, original[3];
                uint64_t output[] = {1, UINT64_MAX, 2};
                memcpy(original, request, sizeof request);
                size_t span = off + count * stride + 8;
                memset(state, 0xb7, span);
                for (unsigned j = 0; j < count; ++j) {
                    uint64_t gen = mode == 0 ? UINT32_MAX : mode == 1 ? UINT32_MAX - 1 : j;
                    uint64_t busy = (j == slot || (j > slot && mode == 2)) ? 0 :
                                    (j & 1) ? UINT32_MAX : 1;
                    state[off / 8 + j * words] = (busy << 32) | gen;
                }
                memcpy(expected, state, span);
                uint64_t result = 0;
                if (slot < count) {
                    result = off + slot * stride;
                    uint64_t *p = expected + result / 8;
                    *p = (UINT64_C(1) << 32) + (uint32_t)(*p + 1);
                    memset(p + 1, 0, stride - 8);
                }
                if (test_alloc_slot(request, state, output + 1) || output[1] != result ||
                    output[0] != 1 || output[2] != 2 || memcmp(original, request, sizeof request) ||
                    memcmp(expected, state, span)) {
                    fprintf(stderr, "allocation mismatch stride %u slot %u mode %u\n", stride, slot, mode);
                    return 1;
                }
                ++cases;
            }
        }
    }
    printf("slot allocation passed %u cases\n", cases);
    return cases == 4112 ? 0 : 1;
}
