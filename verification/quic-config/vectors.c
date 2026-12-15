#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern CORE_ABI uint64_t test_quic_config(const uint64_t *, uint64_t *);

int main(void)
{
    const uint64_t windows[] = {65536,65537,131072,1073741823,1073741824};
    const uint64_t modes[] = {1,3};
    const unsigned src[] = {8,16,24,32,40,88,96,712,720,184,728,736,744,752};
    for (unsigned k = 0; k < 2560; ++k) {
        uint64_t config[99], snapshot[99], output[26], expected[26];
        for (unsigned j = 0; j < 99; ++j)
            config[j] = (UINT64_C(0x9e3779b97f4a7c15)*(k+1)) ^ (UINT64_C(0x0101010101010101)*j);
        uint64_t *q = config + 1;
        q[768/8] = windows[k%5];
        q[704/8] = modes[(k/5)%2];
        q[8/8] = 1 + (k/10)%2;
        memcpy(snapshot, config, sizeof config);
        memset(output, 0xa5, sizeof output);
        memcpy(expected, output, sizeof output);
        uint64_t *v = expected + 1;
        v[0] = 192;
        v[1] = 1;
        for (unsigned j = 0; j < 14; ++j) v[j+2] = q[src[j]/8];
        v[16] = q[96] + 16384;
        v[17] = (q[88] >> 1) & 1;
        v[18] = q[95];
        memset(v+19, 0, 40);
        if (test_quic_config(q, output+1) || memcmp(config, snapshot, sizeof config) ||
            memcmp(output, expected, sizeof output)) {
            fprintf(stderr, "config mismatch at %u\\n", k);
            return 1;
        }
    }
    puts("PASS quic-config 2560 cases");
    return 0;
}
