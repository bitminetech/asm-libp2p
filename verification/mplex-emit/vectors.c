#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_mplex_emit(void *, const uint64_t *, void *, uint64_t *);

enum { CONN = 2048, TABLE = 4096, STREAM = TABLE + 368, BASE = 8192, CAP = 4096,
       LIMIT = 2048, EXTENT = BASE + CAP };
enum { SYN = 2, ACK = 4, FIN = 8, SENT = 16, RST = 32, REMOTE = 64, DEAD = 256 };
#define NONE UINT64_MAX
#define MARK UINT64_C(0xa1b2c3d4e5f60718)
static uint64_t data[EXTENT/8+2], want[EXTENT/8+2];
static uint64_t wire[LIMIT/8+3], expected[LIMIT/8+3];

static unsigned char *varint(unsigned char *p, uint64_t x) {
    while (x >= 128) {
        *p++ = (unsigned char)(128 | (x & 127));
        x >>= 7;
    }
    *p++ = (unsigned char)x;
    return p;
}

static unsigned char *header(unsigned char *p, uint64_t id, unsigned kind, uint64_t len) {
    return varint(varint(p, (id << 3) | kind), len);
}

static uint64_t oracle(uint64_t *state, unsigned char *p, uint64_t room) {
    uint64_t *s = state + STREAM/8;
    unsigned char *start = p, *end = p+room;
    unsigned local = s[3]&1;
    if (s[3] & RST) {
        if (room < 16) return 0;
        s[3] |= DEAD;
        return header(p,s[2],5+local,0)-start;
    }
    if (s[3] & SYN) {
        if (room < 48) return 0;
        char name[24];
        int n = snprintf(name,sizeof name,"%llu",(unsigned long long)s[2]);
        p = header(p,s[2],0,n);
        memcpy(p,name,n);
        p += n;
        s[3] &= ~(uint64_t)SYN;
    }
    while (s[11] != NONE) {
        room = end-p;
        if (room < 17) return p-start;
        const uint64_t pos = s[11]-BASE-16;
        uint64_t *block = state + (BASE+pos)/8;
        uint64_t count = block[3]-block[4];
        if (count > room-16) count = room-16;
        p = header(p,s[2],1+local,count);
        memcpy(p, (unsigned char *)(block+5)+block[4], count);
        p += count;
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
        if (end-p < 16) return p-start;
        p = header(p,s[2],3+local,0);
        s[3] |= SENT;
    }
    if ((s[3] & (SENT|REMOTE)) == (SENT|REMOTE)) s[3] |= DEAD;
    return p-start;
}

static int check(unsigned flags, uint64_t id, unsigned n, unsigned len,
                 unsigned room, unsigned skip) {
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
    s[3] = flags;
    s[11] = n ? BASE+16 : NONE;
    s[12] = n ? BASE+16+(n-1)*2048 : NONE;
    s[13] = 0;
    s[8] = 1000;
    s[9] = 2345;
    s[10] = 222;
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
    uint64_t result = test_mplex_emit(state, args+1, wire+1, used+1);
    if (result || used[1] != count || used[0] != MARK || used[2] != MARK ||
        memcmp(snapshot, args, sizeof args) || memcmp(wire, expected, sizeof wire) ||
        memcmp(data, want, sizeof data)) {
        size_t pos = 0;
        while (pos < EXTENT/8+2 && data[pos] == want[pos]) ++pos;
        fprintf(stderr,"flags=%u id=%llu n=%u len=%u room=%u skip=%u word=%zu\n",
            flags,(unsigned long long)id,n,len,room,skip,pos);
        return 1;
    }
    return 0;
}

int main(void) {
    const unsigned flags[] = {0,1,SYN|1,RST,RST|1|SYN|FIN,FIN,FIN|1|REMOTE,FIN|SENT,
                              SENT|REMOTE,SYN|1|FIN|REMOTE};
    const unsigned lens[] = {1,127,128,963};
    const uint64_t ids[] = {0,9,10,15,16,2048,UINT64_C(0x1fffffffffffffff)};
    const unsigned rooms[] = {0,15,16,17,18,31,32,47,48,49,97,143,144,LIMIT};
    unsigned cases = 0;
    for (unsigned f = 0; f < sizeof flags/sizeof *flags; ++f)
    for (unsigned u = 0; u < sizeof ids/sizeof *ids; ++u)
    for (unsigned n = 0; n < 3; ++n)
    for (unsigned l = 0; l < (n ? 4u : 1u); ++l)
    for (unsigned r = 0; r < sizeof rooms/sizeof *rooms; ++r) {
        if (check(flags[f],ids[u],n,lens[l],rooms[r],cases%8)) return 1;
        ++cases;
    }
    printf("PASS %u mplex-emit cases\n", cases);
    return 0;
}
