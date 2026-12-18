#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_gs_idontwant(void *, uint64_t *);

enum { BASE = 8192, CAP = 65536, HEAP = 1464, SIZE = 1472, HEAD = 1592, USED = 1976 };
#define NIL UINT64_MAX
#define MARK (UINT64_C(1) << 32)

static uint64_t arena[(BASE+CAP)/8+2], reference[(BASE+CAP)/8+2];
static uint64_t *const s = arena+1;
static uint64_t *const r = reference+1;

static uint64_t *block(uint64_t *state, unsigned off) {
    return state + (BASE + off)/8;
}


enum { PEERS = 4096, MATRIX = 5504, TOPICS = 6464, ID = 8000, COUNT = 5 };
static uint64_t req[196760/8+2], expected[196760/8+2];

static int run(unsigned len, unsigned mode, unsigned first, unsigned sender,
               unsigned config, unsigned room) {
    unsigned order = len <= 17 ? 6 : 7;
    unsigned topic = first%3;
    unsigned payload = len+4, body = payload+2, total = body+1;
    memset(arena, 0x5a, sizeof arena);
    memset(req, 0xa7, sizeof req);
    s[HEAP/8] = BASE;
    s[SIZE/8] = CAP;
    s[USED/8] = CAP - (room<<order);
    for (unsigned i = 0; i < 48; ++i) s[HEAD/8+i] = NIL;
    if (room) s[HEAD/8+order] = 0;
    for (unsigned i = 0; i < room; ++i) {
        uint64_t *b = block(s,256*i);
        b[0] = MARK+order;
        b[1] = i+1 < room ? (i+1)*256 : NIL;
        b[2] = i ? (i-1)*256 : NIL;
    }
    s[1168/8] = mode ? 1024 : 0;
    s[1216/8] = config & 1;
    s[720/8] = 16;
    s[1312/8] = 2048;
    s[1328/8] = PEERS;
    s[1336/8] = COUNT;
    s[1344/8] = TOPICS;
    s[1352/8] = 3;
    s[1360/8] = MATRIX;
    s[(TOPICS+456*topic+8)/8] = (config & 2) ? 4 : 0;
    for (unsigned i = 0; i < COUNT; ++i) {
        unsigned g = (first+i)%10;
        unsigned peer = PEERS+184*i, stream = 2048+368*i;
        s[peer/8] = (g == 7 ? 2 : 1)*MARK + 11+i;
        s[(peer+72)/8] = g == 5 ? 8 : g == 6 ? 2 : g == 4 ? 74 : 10;
        s[(peer+80)/8] = g == 8 ? NIL : i;
        s[(MATRIX+64*(3*i+topic))/8] = g == 9 ? 1 : g == 4 ? 19 : 3;
        s[(stream+88)/8] = s[(stream+96)/8] = NIL;
        s[(stream+104)/8] = 0;
    }
    uint8_t *id = (uint8_t *)s+ID;
    for (unsigned i = 0; i < len; ++i) id[i] = (uint8_t)(i*137+first);
    uint64_t *a = req+1;
    a[0] = mode == 1 ? 1023 : mode == 2 ? 1024 : NIL;
    a[1] = PEERS+184*sender;
    a[2] = MATRIX+64*topic;
    a[3] = 192;
    a[4] = config == 3 ? 16 : 0;
    a[12] = 42; a[13] = len+2; a[14] = 0;
    a[15] = 10; a[16] = len; a[17] = ID; a[18] = 0;
    memcpy(reference,arena,sizeof arena);
    memcpy(expected,req,sizeof req);
    uint64_t *out = expected+1+6;
    unsigned used = 0;
    for (unsigned i = 0; mode >= 2 && i < COUNT; ++i) {
        unsigned g = (first+i)%10;
        if (i == sender || g >= 5 || (g == 4 && config == 3)) continue;
        out[0] = out[1] = 0;
        out[2] = payload; out[3] = 3; out[4] = body;
        out[5] = PEERS+184*i;
        if (used == room) continue;
        unsigned off = used*256, stream = 2048+368*i;
        uint64_t *b = block(r,off);
        out[0] = BASE+off+16; out[1] = 1;
        b[0] = order; b[2] = NIL; b[3] = total; b[4] = 0;
        uint8_t *wire = (uint8_t *)(b+5);
        wire[0] = (uint8_t)body; wire[1] = 26; wire[2] = (uint8_t)payload;
        wire[3] = 42; wire[4] = (uint8_t)(len+2); wire[5] = 10; wire[6] = (uint8_t)len;
        memcpy(wire+7,id,len);
        r[(stream+88)/8] = r[(stream+96)/8] = out[0];
        r[(stream+104)/8] = total;
        r[USED/8] += 1u<<order;
        r[HEAD/8+order] = b[1];
        if (++used < room) block(r,used*256)[2] = NIL;
    }
    return test_gs_idontwant(s,a) || memcmp(req,expected,sizeof req) ||
        memcmp(arena,reference,sizeof arena);
}

int main(void) {
    const unsigned lengths[] = {1,17,18,32};
    const unsigned rooms[] = {0,1,4};
    unsigned count = 0;
    for (unsigned n = 0; n < 4; ++n)
        for (unsigned mode = 0; mode < 4; ++mode)
            for (unsigned first = 0; first < 10; ++first)
                for (unsigned sender = 0; sender < COUNT; ++sender)
                    for (unsigned config = 0; config < 4; ++config)
                        for (unsigned k = 0; k < 3; ++k) {
                            if (run(lengths[n],mode,first,sender,config,rooms[k])) {
                                fprintf(stderr,"gs-idontwant case %u failed\n",count);
                                return 1;
                            }
                            ++count;
                        }
    printf("gs-idontwant: %u cases passed\n", count);
    return count == 9600 ? 0 : 1;
}
