#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_mux_find(const void *, const uint64_t *, uint64_t *);

enum { SLOTS = 37, STRIDE = 368/8, TABLE = 2016/8, TOTAL = TABLE + STRIDE * SLOTS };
int main(void) {
    uint64_t state[TOTAL], saved[TOTAL];
    unsigned cases = 0;
    for (unsigned n = 0; n <= SLOTS; ++n)
    for (unsigned seed = 0; seed < 8; ++seed)
    for (unsigned side = 0; side < 2; ++side)
    for (unsigned hit = 0; hit <= n; ++hit) {
        uint64_t id = (seed < 2) ? seed : UINT64_MAX - seed + 2;
        uint64_t base = TABLE - (seed & 1);
        memset(state, 0xa5, sizeof state);
        state[1312/8] = base*8;
        state[1320/8] = SLOTS;
        uint64_t first = UINT64_MAX, expected = 0;
        for (unsigned k = n; k > 0; --k) {
            unsigned i = k-1;
            unsigned slot = (i * 13 + seed * 7) % SLOTS;
            uint64_t *p = &state[base + slot * STRIDE];
            int matches = i == hit || (i > hit && (i & 1));
            p[16/8] = matches || (i & 1) ? id : (id ^ (UINT64_C(1) << (seed * 9)));
            p[24/8] = (UINT64_MAX - 1) | (matches || !(i & 1) ? side : 1-side);
            p[112/8] = first;
            first = slot;
            if (i == hit) expected = (base + slot * STRIDE)*8;
        }
        uint64_t query[] = {first,id,side};
        uint64_t answer[] = {0x1111,UINT64_MAX,0x2222};
        memcpy(saved,state,sizeof state);
        uint64_t result = test_mux_find(state,query,answer+1);
        if (result || query[0] != first || query[1] != id || query[2] != side ||
                memcmp(saved,state,sizeof state) || answer[0] != 0x1111 ||
                answer[1] != expected || answer[2] != 0x2222) {
            fprintf(stderr,"mux lookup case %u failed\n",cases);
            return 1;
        }
        ++cases;
    }
    printf("mux lookup passed %u cases\n",cases);
    return 0;
}
