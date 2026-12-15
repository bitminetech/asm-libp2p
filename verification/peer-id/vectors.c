#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_peer_id(const uint64_t *, const void *, void *);

int main(void) {
    unsigned cases = 0;
    for (unsigned n = 32; n <= 33; ++n)
    for (unsigned off = 0; off < 8; ++off)
    for (unsigned salt = 0; salt < 256; ++salt) {
        uint64_t job[] = {n,off};
        uint64_t src[5], saved[5], frame[9], want[9];
        for (unsigned i = 0; i < sizeof src; ++i)
            ((uint8_t *)src)[i] = (uint8_t)(i*37 + salt*71 + n);
        if (salt == 0 && n) ((uint8_t *)src)[off+n-1] = 10;
        memcpy(saved,src,sizeof src);
        memset(frame,0x75 + salt,sizeof frame);
        memcpy(want,frame,sizeof frame);
        uint8_t *wire = (uint8_t *)(want + 2);
        wire[0] = 0;
        wire[1] = (uint8_t)(n + 4);
        wire[2] = 8;
        wire[3] = n == 32 ? 1 : 2;
        wire[4] = 18;
        wire[5] = (uint8_t)n;
        memcpy(wire + 6, (const uint8_t *)src + off, n);
        want[1] = 6 + n;
        uint64_t result = test_peer_id(job,src,frame+1);
        if (result || job[0] != n || job[1] != off || memcmp(src,saved,sizeof src)
                || memcmp(frame,want,sizeof frame)) {
            fprintf(stderr,"identity peer ID %u failed\n",cases);
            return 1;
        }
        ++cases;
    }
    printf("identity peer IDs passed %u cases\n",cases);
    return cases == 4096 ? 0 : 1;
}
