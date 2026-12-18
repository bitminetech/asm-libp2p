#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_quic_emit(void *, const uint64_t *, uint64_t *);

enum { TABLE = 2048, STREAM = TABLE + 368, BASE = 4096, CAP = 131072,
       EVENTS = BASE + CAP, LIMIT = 65536, EXTENT = EVENTS + 24 + LIMIT };
enum { SYN = 2, FIN = 8, SENT = 16, RST = 32, REMOTE = 64, DEAD = 256 };
#define NONE UINT64_MAX
#define MARK UINT64_C(0xa1b2c3d4e5f60718)
#define HANDLE UINT64_C(0x1234567800000001)
static uint64_t data[EXTENT/8 + 2], want[EXTENT/8 + 2];

static uint64_t *reserve(uint64_t *events, unsigned kind, unsigned size) {
    if (events[0] - 24 - events[2] < size) return NULL;
    uint64_t *record = events + 3 + events[2]/8;
    events[2] += size;
    record[0] = size;
    record[1] = kind;
    record[size/8-1] = 0;
    return record;
}

static uint64_t oracle(uint64_t *state, uint64_t conn) {
    uint64_t *s = state + STREAM/8, *events = state + EVENTS/8, *r;
    if (s[3] & RST) {
        if (s[2]) {
            r = reserve(events, 6, 32);
            if (!r) return 1;
            r[2] = s[2];
        }
        s[3] |= DEAD;
        return 0;
    }
    if (s[3] & SYN) {
        r = reserve(events, 3, 32);
        if (!r) return 1;
        r[2] = conn;
        r[3] = HANDLE;
        s[3] &= ~(uint64_t)SYN;
    }
    if (!s[2]) return 0;
    while (s[11] != NONE) {
        if (s[45] >= state[1288/8]) return 0;
        const uint64_t room = events[0] - 24 - events[2];
        if (room <= 40) return 1;
        const uint64_t pos = s[11]-BASE-16;
        uint64_t *block = state + (BASE+pos)/8;
        uint64_t count = block[3]-block[4];
        if (count > 16384) count = 16384;
        if (count > room-40) count = room-40;
        if (count > state[1288/8]-s[45]) count = state[1288/8]-s[45];
        r = reserve(events, 4, 32 + ((count+7)/8)*8);
        if (!r) return 1;
        r[2] = s[2];
        r[3] = count;
        memcpy(r+4, (unsigned char *)(block+5)+block[4], count);
        s[45] += count;
        s[13] -= count;
        block[4] += count;
        if (block[4] == block[3]) {
            s[11] = block[2];
            if (s[11] == NONE) s[12] = NONE;
            state[1976/8] -= 32768;
            uint64_t *head = state + 1592/8 + 15;
            block[0] = (UINT64_C(1)<<32) | 15;
            block[1] = *head;
            block[2] = NONE;
            if (*head != NONE) state[(BASE+*head+16)/8] = pos;
            *head = pos;
        }
    }
    if ((s[3] & FIN) && !(s[3] & SENT)) {
        r = reserve(events, 5, 24);
        if (!r) return 1;
        r[2] = s[2];
        s[3] |= SENT;
    }
    if ((s[3] & (SENT|REMOTE)) == (SENT|REMOTE)) s[3] |= DEAD;
    return 0;
}

static int check(unsigned flags, unsigned id, unsigned n, unsigned len,
                 unsigned window, unsigned room) {
    uint64_t args[] = {MARK, MARK-7, STREAM, MARK}, full[] = {MARK, MARK, MARK};
    uint64_t *state = data+1;
    memset(data, 0xd3, sizeof data);
    state[1288/8] = window;
    state[1312/8] = TABLE;
    state[1320/8] = 4;
    state[1464/8] = BASE;
    state[1472/8] = CAP;
    state[1504/8] = EVENTS;
    state[1976/8] = CAP;
    for (unsigned j = 0; j < 48; ++j) state[1592/8+j] = NONE;
    for (unsigned j = 0; j < 4; ++j) state[(BASE + 32768*j)/8] = 15;
    uint64_t *s = state + STREAM/8;
    s[0] = UINT64_C(0x112345678);
    s[2] = id;
    s[3] = flags | 1;
    s[11] = n ? BASE+16 : NONE;
    s[12] = n ? BASE+16+(n-1)*65536 : NONE;
    s[13] = 0;
    s[45] = 7;
    for (unsigned j = 0; j < n; ++j) {
        uint64_t *block = state + (BASE + 65536*j)/8;
        block[2] = j+1 < n ? BASE+65536+16 : NONE;
        block[3] = 3+(j ? 19 : len);
        block[4] = 3;
        s[13] += block[3]-3;
        for (unsigned k = 0; k < block[3]; ++k)
            ((unsigned char *)(block+5))[k] = (unsigned char)(k*37+j+11);
    }
    state[EVENTS/8] = LIMIT+24;
    state[EVENTS/8+1] = 24;
    state[EVENTS/8+2] = LIMIT-room;
    memcpy(want, data, sizeof data);
    uint64_t expected = oracle(want+1, args[1]);
    uint64_t result = test_quic_emit(state, args+1, full+1);
    if (result || full[1] != expected || full[0] != MARK || full[2] != MARK ||
        args[0] != MARK || args[1] != MARK-7 || args[2] != STREAM || args[3] != MARK ||
        memcmp(data, want, sizeof data)) {
        size_t pos = 0;
        while (pos < EXTENT/8+2 && data[pos] == want[pos]) ++pos;
        fprintf(stderr,"flags=%u id=%u n=%u len=%u window=%u room=%u word=%zu\n",
            flags,id,n,len,window,room,pos);
        return 1;
    }
    return 0;
}

int main(void) {
    const unsigned flags[] = {0,SYN,RST,RST|SYN|FIN,FIN,FIN|REMOTE,FIN|SENT,SENT|REMOTE};
    const unsigned lens[] = {1,8,17,16385,32725};
    const unsigned windows[] = {6,7,8,24,16391,65536};
    const unsigned rooms[] = {0,16,24,32,40,48,72,80,96,120,16432,LIMIT};
    unsigned cases = 0;
    for (unsigned f = 0; f < 8; ++f)
    for (unsigned id = 0; id < 2; ++id)
    for (unsigned n = 0; n < 3; ++n)
    for (unsigned l = 0; l < (n ? 5u : 1u); ++l)
    for (unsigned w = 0; w < (n ? 6u : 1u); ++w)
    for (unsigned r = 0; r < 12; ++r) {
        if (check(flags[f], id*12345, n, lens[l], windows[w], rooms[r])) return 1;
        ++cases;
    }
    printf("PASS %u quic-emit cases\n", cases);
    return 0;
}
