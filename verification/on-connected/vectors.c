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

extern CORE_ABI uint64_t test_on_connected(uint64_t *, const void *, const uint64_t *);

int main(void)
{
    static const _Alignas(8) unsigned char proposal[32] = "\023/multistream/1.0.0\n\007/noise\n";
    unsigned cases = 0;
    for (unsigned used = 0; used <= 768; ++used)
    for (unsigned m = 0; m < 6; ++m)
    for (unsigned i = 0; i < 4; ++i) {
        uint64_t state[674], expected[674], event[3], saved[3];
        const uint64_t gen = i & 2 ? 0xffffffff : 42;
        const uint64_t index = m == 1 ? 2 : m == 2 ? 0xffffffff : i & 1;
        const unsigned pos = 1 + 251 + (i & 1) * 210;
        memset(state, 0xa5, sizeof state);
        memset(event, 0xf4, sizeof event);
        event[2] = (gen << 32) | index;
        memcpy(saved, event, sizeof event);
        state[1+162] = 2008;
        state[1+163] = 2;
        state[pos] = (m == 3 ? gen-1 : gen) | ((uint64_t)(m == 4 ? 3 : 1) << 32);
        state[pos+1] = (m == 5 ? 1024 : 0) | (i & 1 ? 16 : 0) |
                       (i & 2 ? UINT64_C(0xf00d000000000002) : 0);
        state[pos+19] = used;
        state[pos+203] = used / 2;
        memcpy(expected, state, sizeof state);
        if (m == 0 && used <= 740) {
            expected[pos] = (UINT64_C(3) << 32) | gen;
            expected[pos+1] |= 16;
            expected[pos+19] = expected[pos+203] = used+28;
            memcpy((unsigned char *)(expected+pos+20)+used, proposal, 28);
        }
        if (test_on_connected(state+1, proposal, event) != (m == 0 && used > 740) ||
            memcmp(state, expected, sizeof state) || memcmp(saved, event, sizeof event)) {
            fprintf(stderr, "connected mismatch at %u/%u/%u\n", used, m, i);
            return 1;
        }
        ++cases;
    }
    printf("PASS on-connected %u cases\n", cases);
    return 0;
}
