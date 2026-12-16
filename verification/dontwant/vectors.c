#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_dontwant(const void *, const void *, uint64_t *);

static int run(unsigned n, unsigned slots, unsigned peer, unsigned mode) {
    uint64_t state[256+3*31*6+2], snapshot[256+3*31*6+2];
    uint64_t *s = state+1;
    const uint64_t now = mode >= 4 ? 1 : 100;
    const unsigned goal = mode == 0 ? 0 : mode % 2 == 0 ? slots-1 : slots/2;
    const uint64_t expected = slots && (mode == 0 || mode == 2 || mode == 4);
    uint64_t req[] = {UINT64_MAX,peer,n,UINT64_MAX};
    uint64_t id[6], original[6];
    uint8_t *bytes = (uint8_t *)(id+1);
    memset(state,0x6b,sizeof state);
    memset(id,0xa5,sizeof id);
    s[1176/8] = slots;
    s[1184/8] = mode == 3 ? 0 : 5;
    s[1480/8] = 2048;
    s[1568/8] = now;
    for (unsigned j = 0; j < n; ++j) bytes[j] = (uint8_t)(j*137+peer+mode);
    for (unsigned row = 0; row < 3; ++row) {
        for (unsigned i = 0; i < slots; ++i) {
            uint64_t *record = s+256+6*(row*slots+i);
            uint8_t *data = (uint8_t *)(record+2);
            memset(data,0x7e,32);
            memcpy(data,bytes,n);
            record[0] = now-4;
            record[1] = n;
            if (row != peer) continue;
            if (i != goal) {
                if (i % 3 == 0) record[1] = 0;
                else if (i % 3 == 1) record[0] = now-5;
                else data[n-1] ^= 1;
            } else if (mode == 1) record[0] = now-5;
            else if (mode == 5) record[0] = now+1;
            else if (mode == 6) record[1] = (n+1)%33;
            else if (mode == 7) data[0] ^= 1;
        }
    }
    memcpy(snapshot,state,sizeof state);
    memcpy(original,id,sizeof id);
    return test_dontwant(s,bytes,req+1) || req[0] != UINT64_MAX ||
        req[1] != expected || req[2] != n || req[3] != UINT64_MAX ||
        memcmp(state,snapshot,sizeof state) || memcmp(original,id,sizeof id);
}

int main(void) {
    const unsigned sizes[] = {0,1,2,7,31};
    unsigned count = 0;
    for (unsigned n = 1; n <= 32; ++n)
        for (unsigned k = 0; k < sizeof sizes / sizeof sizes[0]; ++k)
            for (unsigned peer = 0; peer < 3; ++peer)
                for (unsigned mode = 0; mode < 8; ++mode) {
                    if (run(n,sizes[k],peer,mode)) {
                        fprintf(stderr,"ring case %u %u %u %u failed\n",n,sizes[k],peer,mode);
                        return 1;
                    }
                    ++count;
                }
    printf("PASS %u ring cases\n",count);
    return 0;
}
