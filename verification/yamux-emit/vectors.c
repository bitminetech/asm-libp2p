#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_yamux_emit(void *, const uint64_t *, void *, uint64_t *);

enum { CONN = 2048, TABLE = 4096, STREAM = TABLE + 368, BASE = 8192, CAP = 4096,
       LIMIT = 2048, EXTENT = BASE + CAP };
enum { SYN = 2, ACK = 4, FIN = 8, SENT = 16, RST = 32, REMOTE = 64, DEAD = 256 };
#define NONE UINT64_MAX
#define MARK UINT64_C(0xa1b2c3d4e5f60718)
static uint64_t data[EXTENT/8+2], want[EXTENT/8+2];
static uint64_t wire[LIMIT/8+3], expected[LIMIT/8+3];

static void be32(unsigned char *dst, uint32_t v) {
    for (int i = 0; i < 4; ++i) dst[i] = (unsigned char)(v >> (24-8*i));
}

static void header(unsigned char *p, unsigned kind, unsigned flags, unsigned id, uint64_t length) {
    p[0] = 0; p[1] = (unsigned char)kind; p[2] = 0; p[3] = (unsigned char)flags;
    be32(p+4, id);
    be32(p+8, (uint32_t)length);
}

static uint64_t oracle(uint64_t *state, unsigned char *p, uint64_t room) {
    uint64_t *s = state + STREAM/8;
    unsigned char *start = p;
    if (s[3] & RST) {
        if (room < 12) return 0;
        header(p, 1, 8, s[2], 0);
        s[3] |= DEAD;
        return 12;
    }
    if (s[3] & (SYN|ACK)) {
        if (room < 12) return 0;
        header(p, 1, (s[3]&ACK) ? 2 : 1, s[2], 0);
        if (s[3]&ACK) --state[(CONN+1536)/8];
        s[3] &= ~(uint64_t)(SYN|ACK);
        p += 12;
        room -= 12;
    }
    if (s[10] >= 65536) {
        if (room < 12) return p-start;
        header(p, 1, 0, s[2], s[10]);
        s[9] += s[10];
        s[10] = 0;
        p += 12;
        room -= 12;
    }
    while (s[11] != NONE) {
        if (s[8] == 0 || room < 13) return p-start;
        const uint64_t pos = s[11]-BASE-16;
        uint64_t *block = state + (BASE+pos)/8;
        uint64_t count = block[3]-block[4];
        if (count > room-12) count = room-12;
        if (count > s[8]) count = s[8];
        header(p, 0, 0, s[2], count);
        memcpy(p+12, (unsigned char *)(block+5)+block[4], count);
        p += 12+count;
        room -= 12+count;
        s[8] -= count;
        s[13] -= count;
        block[4] += count;
        if (block[4] == block[3]) {
            s[11] = block[2];
            if (s[11] == NONE) s[12] = NONE;
            state[1976/8] -= 1024;
            uint64_t *head = state + 1592/8 + 10;
            block[0] = (UINT64_C(1)<<32) | 10;
            block[1] = *head;
            block[2] = NONE;
            if (*head != NONE) state[(BASE+*head+16)/8] = pos;
            *head = pos;
        }
    }
    if ((s[3] & FIN) && !(s[3] & SENT)) {
        if (room < 12) return p-start;
        header(p, 1, 4, s[2], 0);
        s[3] |= SENT;
        p += 12;
    }
    if ((s[3] & (SENT|REMOTE)) == (SENT|REMOTE)) s[3] |= DEAD;
    return p-start;
}

static int check(unsigned flags, unsigned id, unsigned n, unsigned len,
                 unsigned window, unsigned room, unsigned pending, unsigned skip) {
    uint64_t args[] = {MARK, CONN, STREAM, skip, room, MARK};
    uint64_t snapshot[6], used[] = {MARK, MARK, MARK};
    memcpy(snapshot, args, sizeof args);
    memset(wire, 0x97, sizeof wire);
    memcpy(expected, wire, sizeof wire);
    uint64_t *state = data+1;
    memset(data, 0xd3, sizeof data);
    state[1296/8] = CONN;
    state[1304/8] = 1;
    state[(CONN+1536)/8] = 3;
    state[1312/8] = TABLE;
    state[1320/8] = 4;
    state[1464/8] = BASE;
    state[1472/8] = CAP;
    state[1976/8] = CAP;
    for (unsigned j = 0; j < 48; ++j) state[1592/8+j] = NONE;
    for (unsigned j = 0; j < 4; ++j) state[(BASE + 1024*j)/8] = 10;
    uint64_t *s = state + STREAM/8;
    s[0] = UINT64_C(0x112345678);
    s[2] = id;
    s[3] = flags | 1;
    s[11] = n ? BASE+16 : NONE;
    s[12] = n ? BASE+16+(n-1)*2048 : NONE;
    s[13] = 0;
    s[8] = window;
    s[9] = 2345;
    s[10] = pending;
    for (unsigned j = 0; j < n; ++j) {
        uint64_t *block = state + (BASE + 2048*j)/8;
        block[2] = j+1 < n ? BASE+2048+16 : NONE;
        block[3] = 3+(j ? 19 : len);
        block[4] = 3;
        s[13] += block[3]-3;
        for (unsigned k = 0; k < block[3]; ++k)
            ((unsigned char *)(block+5))[k] = (unsigned char)(k*37+j+11);
    }
    memcpy(want, data, sizeof data);
    uint64_t count = oracle(want+1, (unsigned char *)(expected+1)+skip, room);
    uint64_t result = test_yamux_emit(state, args+1, wire+1, used+1);
    if (result || used[1] != count || used[0] != MARK || used[2] != MARK ||
        memcmp(snapshot, args, sizeof args) || memcmp(wire, expected, sizeof wire) ||
        memcmp(data, want, sizeof data)) {
        size_t pos = 0;
        while (pos < EXTENT/8+2 && data[pos] == want[pos]) ++pos;
        fprintf(stderr,"flags=%u n=%u len=%u window=%u room=%u skip=%u pending=%u word=%zu\n",
            flags,n,len,window,room,skip,pending,pos);
        return 1;
    }
    return 0;
}

int main(void) {
    const unsigned flags[] = {0,SYN,ACK,RST,RST|SYN|FIN,FIN,FIN|REMOTE,FIN|SENT,
                              SENT|REMOTE,ACK|FIN|REMOTE,SYN|ACK};
    const unsigned lens[] = {1,8,17,963};
    const unsigned windows[] = {0,1,19,2048};
    const unsigned rooms[] = {0,11,12,13,23,24,25,35,36,37,48,49,97,LIMIT};
    const unsigned pending[] = {65535,65536,0x1020304};
    unsigned cases = 0;
    for (unsigned f = 0; f < 11; ++f)
    for (unsigned u = 0; u < 3; ++u)
    for (unsigned n = 0; n < 3; ++n)
    for (unsigned l = 0; l < (n ? 4u : 1u); ++l)
    for (unsigned w = 0; w < (n ? 4u : 1u); ++w)
    for (unsigned r = 0; r < 14; ++r) {
        if (check(flags[f],0x89abcdefu,n,lens[l],windows[w],rooms[r],pending[u],cases%8)) return 1;
        ++cases;
    }
    printf("PASS %u yamux-emit cases\n", cases);
    return 0;
}
