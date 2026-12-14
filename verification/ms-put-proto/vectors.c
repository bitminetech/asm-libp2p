#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_ms_put_proto(const uint64_t *, const void *, void *);

int main(void) {
    unsigned cases = 0;
    for (unsigned n = 0; n <= 128; ++n)
    for (unsigned off = 0; off < 8; ++off)
    for (unsigned salt = 0; salt < 4; ++salt) {
        uint64_t job[] = {n,off};
        uint64_t src[18], saved[18], frame[20], want[20];
        for (unsigned i = 0; i < sizeof src; ++i)
            ((uint8_t *)src)[i] = (uint8_t)(i*37 + salt*71 + n);
        if (salt == 0 && n) ((uint8_t *)src)[off+n-1] = 10;
        memcpy(saved,src,sizeof src);
        memset(frame,0x75 + salt,sizeof frame);
        memcpy(want,frame,sizeof frame);
        uint8_t *wire = (uint8_t *)(want + 2);
        unsigned size = n+1, width = 0;
        do {
            unsigned low = size & 127;
            size >>= 7;
            wire[width++] = (uint8_t)(low | (size ? 128 : 0));
        } while (size);
        memcpy(wire + width, (const uint8_t *)src + off, n);
        wire[width+n] = 10;
        want[1] = width + n + 1;
        uint64_t result = test_ms_put_proto(job,src,frame+1);
        if (result || job[0] != n || job[1] != off || memcmp(src,saved,sizeof src)
                || memcmp(frame,want,sizeof frame)) {
            fprintf(stderr,"multistream frame %u failed\n",cases);
            return 1;
        }
        ++cases;
    }
    printf("multistream protocol framing passed %u cases\n",cases);
    return 0;
}
