#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_stream_free(uint64_t *, const uint64_t *);

enum { CONN = 2048, ROWS = 4096, SLOT = ROWS+368, PEERS = 5632, PEER = PEERS+184, HEAP = 8192, CAP = 65536 };
#define NONE UINT64_MAX

static int sample(unsigned links, unsigned depth, unsigned owned, unsigned kind, unsigned bits) {
    static uint64_t state[(HEAP+CAP)/8+2], want[(HEAP+CAP)/8+2];
    uint64_t q[20], before[20];
    memset(state, 0xa5, sizeof state);
    state[1296/8] = CONN;
    state[1304/8] = 1;
    state[1312/8] = ROWS;
    state[1320/8] = 4;
    state[1328/8] = PEERS;
    state[1336/8] = 2;
    state[1464/8] = HEAP;
    state[1472/8] = CAP;
    for (unsigned i = 0; i < 48; i++) state[1592/8+i] = NONE;
    state[1976/8] = CAP;
    for (unsigned i = 0; i < CAP; i += 64) state[(HEAP+i)/8] = 6;
    for (unsigned i = 0; i < depth; i++)
        state[(HEAP+128*i+16)/8] = i+1 == depth ? NONE : HEAP+128*(i+1)+16;
    uint64_t *row = state + SLOT/8, *conn = state + CONN/8, *peer = state + PEER/8;
    const unsigned gossip = (kind == 1 || kind == 2);
    q[0] = SLOT;
    q[1] = row[312/8] = (owned & 1) ? HEAP+128*depth+16 : 0;
    q[2] = row[288/8] = (owned & 2) ? HEAP+128*(depth+(owned & 1))+16 : 0;
    q[3] = 1;
    q[4] = CONN;
    q[5] = (links & 1) ? ROWS+112 : CONN+1520;
    q[6] = (links & 2) ? ROWS+736+120 : 0;
    q[7] = gossip ? PEER : 0;
    q[8] = row[3] = UINT64_C(0x8000000000000081);
    q[9] = row[96/8] = depth ? HEAP+128*(depth-1)+16 : NONE;
    q[10] = row[104/8] = depth*16;
    q[11] = 0xffffffff;
    row[0] = UINT64_C(0x1ffffffff);
    row[1] = 0;
    row[4] = kind%4;
    row[7] = kind < 4 ? 1 : NONE;
    row[11] = depth ? HEAP+16 : NONE;
    q[12] = row[14] = (links & 2) ? 2 : NONE;
    q[13] = row[15] = (links & 1) ? 0 : NONE;
    conn[1520/8] = (links & 1) ? 0 : 1;
    state[q[5]/8] = 1;
    if (q[6]) state[q[6]/8] = 1;
    q[14] = conn[1528/8] = 1+(links&1)+(links>>1);
    q[15] = conn[1544/8] = (bits & 1) ? 1 : NONE;
    q[16] = conn[1464/8] = (bits & 2) ? 1 : 0;
    q[17] = peer[10] = (bits & 4) ? 1 : 2;
    q[18] = peer[11] = (bits & 8) ? 1 : NONE;
    q[19] = peer[9] = NONE;
    memcpy(before, q, sizeof q);
    memcpy(want, state, sizeof state);
    want[SLOT/8] = q[11];
    want[SLOT/8+11] = NONE;
    want[q[5]/8] = q[12];
    if (q[6]) want[q[6]/8] = q[13];
    want[CONN/8+1528/8]--;
    if (bits & 1) want[CONN/8+1544/8] = NONE;
    if (bits & 2) want[CONN/8+1464/8] = NONE;
    if (gossip && (bits & 4)) {
        want[PEER/8+10] = NONE;
        want[PEER/8+9] &= ~UINT64_C(14);
    }
    if (gossip && (bits & 8)) want[PEER/8+11] = NONE;
    const unsigned total = depth+(owned&1)+(owned>>1);
    for (unsigned i = 0; i < total; i++) {
        uint64_t *h = want + (HEAP+128*i)/8;
        h[0] = UINT64_C(0x100000006);
        h[1] = i ? 128*(i-1) : NONE;
        h[2] = NONE;
        if (i) want[(HEAP+128*(i-1)+16)/8] = 128*i;
        want[1976/8] -= 64;
        want[1592/8+6] = 128*i;
    }
    return test_stream_free(state, q) || memcmp(q, before, sizeof q) ||
           memcmp(state, want, sizeof state);
}

int main(void) {
    unsigned cases = 0;
    for (unsigned links = 0; links < 4; links++)
        for (unsigned depth = 0; depth < 5; depth++)
            for (unsigned owned = 0; owned < 4; owned++)
                for (unsigned kind = 0; kind < 8; kind++)
                    for (unsigned bits = 0; bits < 16; bits++) {
                        if (sample(links, depth, owned, kind, bits)) {
                            fprintf(stderr, "FAIL StreamFree %u %u %u %u %u\n", links, depth, owned, kind, bits);
                            return 1;
                        }
                        cases++;
                    }
    printf("StreamFree %u cases passed\n", cases);
    return 0;
}
