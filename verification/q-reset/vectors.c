#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_q_reset(uint64_t *, const uint64_t *, uint64_t *);

enum { CONN = 2048, ROWS = 4096, SLOT = ROWS+368, PEERS = 5632, PEER = PEERS+184, HEAP = 8192, CAP = 65536, MAP = HEAP+CAP, EVENTS = MAP+24 };
#define NONE UINT64_MAX

static int sample(unsigned links, unsigned depth, unsigned owned, unsigned kind, unsigned bits, unsigned mask, unsigned room, unsigned count) {
    static uint64_t state[EVENTS/8+18], want[EVENTS/8+18];
    uint64_t q[27], before[27];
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
    q[8] = row[3] = UINT64_C(0x8000000000000000) |
        (mask & 1) | ((mask & 2) << 6) | ((mask & 4) << 2) | ((mask & 8) << 3);
    row[352/8] = (mask & 16) ? 3 : 1;
    row[48/8] = UINT64_C(0xfedcba9876543210);
    q[20] = UINT64_C(0xffffffff00000001);
    q[21] = 7;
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
    const unsigned mode = (depth + kind + mask + room + count/8) % 8;
    const unsigned budget = (unsigned[]){0,31,32,64}[(depth + room + count/8) % 4];
    state[1488/8] = MAP;
    state[1504/8] = EVENTS;
    q[23] = mode == 0 ? 4 : 2;
    q[22] = UINT64_C(0xaabbccdd00000000) | q[23];
    q[24] = mode == 1 ? 4 : 1;
    if (mode != 0) state[MAP/8+1] = q[24];
    q[25] = mode == 2 ? 0 : 1;
    row[0] = (q[25] << 32) | q[11];
    q[26] = row[2] = q[22] ^ (mode == 3 ? UINT64_C(1)<<32 : 0);
    state[EVENTS/8] = 24 + count + budget;
    state[EVENTS/8+1] = 24;
    state[EVENTS/8+2] = count;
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
    uint64_t actions[16], expected[16];
    memset(actions, 0x56, sizeof actions);
    actions[0] = 24 + count + room;
    actions[1] = 24;
    actions[2] = count;
    memcpy(expected, actions, sizeof actions);
    uint64_t *dst = expected + 3 + count/8;
    if (kind%4 == 3 && (mask & 2) && (mask & 12) != 12 && room >= 24) {
        expected[2] += 24;
        dst[0] = 24;
        dst[1] = 15;
        dst[2] = q[20];
    } else if (kind%4 == 0 && (mask & 17) == 17 && room >= 32) {
        expected[2] += 32;
        dst[0] = 32;
        dst[1] = 12;
        dst[2] = row[48/8];
        dst[3] = q[21];
    }
    if (mode < 4) {
        memcpy(want, state, sizeof state);
        memcpy(expected, actions, sizeof actions);
    } else if (budget >= 32) {
        want[EVENTS/8+2] += 32;
        uint64_t *event = want + EVENTS/8 + 3 + count/8;
        event[0] = 32;
        event[1] = 6;
        event[2] = q[22];
        event[3] = 0;
    }
    return test_q_reset(state, q, actions) || memcmp(actions, expected, sizeof actions) || memcmp(q, before, sizeof q) ||
           memcmp(state, want, sizeof state);
}

int main(void) {
    unsigned cases = 0;
    const unsigned room[] = {0, 23, 24, 31, 32, 64};
    for (unsigned depth = 0; depth < 5; depth++)
        for (unsigned kind = 0; kind < 8; kind++)
            for (unsigned mask = 0; mask < 32; mask++)
                for (unsigned i = 0; i < 6; i++)
                    for (unsigned count = 0; count <= 24; count += 24) {
                        if (sample((depth+i)%4, depth, mask%4, kind, mask%16, mask, room[i], count)) {
                            fprintf(stderr, "FAIL QuicStreamReset %u %u %u %u %u\n", depth, kind, mask, room[i], count);
                            return 1;
                        }
                        cases++;
                    }
    printf("QuicStreamReset %u cases passed\n", cases);
    return 0;
}
