#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_on_datagram(void *, const uint64_t *);

int main(void) {
    static uint64_t state[8256], want[8256], src[8204], before[8204];
    const uint64_t sizes[] = {16,24,32,56,64,72,80,120,128,136,144,256,1280,1536,4096,65600};
    unsigned cases = 0;
    for (size_t n = 0; n < sizeof sizes / sizeof *sizes; ++n) {
        uint64_t size = sizes[n];
        const uint64_t rooms[] = {0,1,7,8,15,size-8,size-1,size,size+1,size+8,size+32};
        for (unsigned offset = 24; offset <= 64; offset += 8)
        for (unsigned count = 0; count <= 128; count += 32)
        for (unsigned j = 0; j < sizeof rooms / sizeof *rooms; ++j) {
            uint64_t cursor = offset + count;
            for (size_t i = 0; i < 8256; ++i) state[i] = 41*i+17;
            state[1] = cursor + rooms[j];
            state[2] = offset;
            state[3] = count;
            for (size_t i = 0; i < 8204; ++i)
                src[i] = UINT64_MAX - (i * UINT64_C(0x102030405060708) + cases);
            src[1] = size;
            src[2] = 24;
            memcpy(before, src, sizeof src);
            memcpy(want, state, sizeof state);
            if (size <= rooms[j]) {
                want[3] += size;
                memcpy(want+1+cursor/8, src+1, size);
                want[2+cursor/8] = 1;
            }
            uint64_t status = test_on_datagram(state+1, src+1);
            if (status != (size > rooms[j]) || memcmp(state, want, sizeof state) ||
                memcmp(src, before, sizeof src)) {
                fprintf(stderr, "datagram receive case %u failed\n", cases);
                return 1;
            }
            ++cases;
        }
    }
    printf("datagram receive passed %u cases\n", cases);
    return 0;
}
