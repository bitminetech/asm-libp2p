#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#pragma STDC FENV_ACCESS ON

#if defined(__x86_64__)
#define CALL __attribute__((sysv_abi))
#else
#define CALL
#endif
extern CALL uint64_t test_gossip_peer_down(uint64_t *state, const uint64_t *request);

enum { PROMISES = 256, TOPICS = PROMISES + 7 * 1024, CELLS = TOPICS + 57 * 32,
       TOTAL = CELLS + 4 * 32 * 8 + 1 };
static uint64_t state[TOTAL], expected[TOTAL];

static int run(unsigned seed) {
    unsigned count = seed % 33;
    unsigned first = CELLS + 3 * count * 8;
    uint64_t request[5] = {3, seed & 8 ? 5 : 17, count, 8 * first, 8 * TOPICS};
    uint64_t saved[5];
    memcpy(saved, request, sizeof saved);
    for (unsigned i=0; i<TOTAL; ++i)
        state[i] = UINT64_C(0xa55a0bad00000000) + i + seed;
    state[920/8] = seed & 4 ? 0 : 1;
    state[1344/8] = TOPICS*8;
    state[1352/8] = count;
    state[1360/8] = CELLS*8;
    state[1440/8] = PROMISES*8;
    for (unsigned i=0; i<1024; ++i)
        state[PROMISES + 7*i] = seed%4 == 0 ? 3 : seed%4 == 1 ? UINT64_MAX : (i + seed)%9;
    for (unsigned i=0; i<count; ++i) {
        uint64_t *t = state + TOPICS + 57*i, *c = state + first + 8*i;
        unsigned k = seed * 37 + 11*i;
        t[0] = k % 5 != 0;
        t[1] = (k/32) % 4;
        c[0] = k % 32;
        c[1] = 2;
        c[4] = UINT64_C(0x3ff0000000000000);
        c[5] = UINT64_C(0x4000000000000000);
        t[36] = ((c[0] >> 1) & 1) + (k%13 == 0);
        t[37] = ((c[0] >> 2) & 1) + (k%17 == 0);
        t[39] = (c[0] & 1) + (k%19 == 0);
        t[49] = UINT64_C(0x4008000000000000);
        t[51] = 3;
    }
    memcpy(expected,state,sizeof state);
    for (unsigned i=0; i<1024; ++i)
        if (expected[PROMISES+7*i] == 3) expected[PROMISES+7*i] = UINT64_MAX;
    for (unsigned i=0; i<count; ++i) {
        uint64_t *t = expected + TOPICS + 57*i, *c = expected + first + 8*i;
        if (!t[0]) continue;
        if (c[0] & 2) {
            if (state[920/8] && (t[1] & 2) && request[1] - c[1] > t[51])
                c[5] = UINT64_C(0x4018000000000000); /* 2 + (3 - 1)^2 = 6 */
            --t[36];
        }
        if (c[0] & 1) --t[39];
        if (c[0] & 4) --t[37];
        c[0] = 0;
        if (!t[1] && !t[36] && !t[37] && !t[39]) t[0] = 0;
    }
    if (test_gossip_peer_down(state,request) || memcmp(request,saved,sizeof saved)) return 1;
    for (unsigned i=0; i<TOTAL; ++i) {
        if (state[i] != expected[i]) {
            fprintf(stderr,"seed %u word %u got %" PRIx64 " expected %" PRIx64 "\n",
                    seed,i,state[i],expected[i]);
            return 1;
        }
    }
    return 0;
}

int main(void) {
    for (unsigned seed=0; seed<1056; ++seed) if (run(seed)) return 1;
    puts("PASS GossipPeerDown 1056 departures");
    return 0;
}
