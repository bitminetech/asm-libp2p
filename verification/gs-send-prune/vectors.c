#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_gs_send_prune(void *, uint64_t *);

enum { BASE = 4096, CAP = 65536, HEAP = 1464, SIZE = 1472, HEAD = 1592, USED = 1976 };
#define NIL UINT64_MAX
#define MARK (UINT64_C(1) << 32)

static uint64_t arena[(BASE+CAP)/8+2], reference[(BASE+CAP)/8+2];
static uint64_t *const s = arena+1;
static uint64_t *const r = reference+1;

static uint64_t *block(uint64_t *state, unsigned off) {
    return state + (BASE + off)/8;
}

static unsigned putvar(uint8_t *p, uint64_t n) {
    unsigned i = 0;
    while (n >= 128) {
        p[i++] = (uint8_t)(n | 128);
        n >>= 7;
    }
    p[i++] = (uint8_t)n;
    return i;
}

static unsigned varbytes(uint64_t n) {
    uint8_t scratch[10];
    return putvar(scratch,n);
}

static int run(unsigned n, unsigned order, unsigned gate, unsigned chained) {
    const unsigned stream = 2416, peer = 3072;
    const uint64_t backlog = gate == 4 ? 17 : gate == 5 ? 16 : 0;
    const int accept = gate == 0 || gate == 5;
    const uint64_t tail = chained && order < 16 ? 36880 : NIL;
    const uint64_t backoff[] = {0, 1, 60, 127, 128, 129, 16383, 16384, MARK, MARK-1,
                                UINT64_C(1) << 63, UINT64_MAX};
    const uint64_t seconds = backoff[(order + gate + chained) % 12];
    uint64_t req[] = {MARK, 11, 12, 13, 14, 15, peer, 3584, 16, seconds, NIL}, out[11];
    memcpy(out, req, sizeof req);
    memset(arena, 0x5a, sizeof arena);
    uint8_t *name = (uint8_t *)s + 3584+32;
    s[(3584+16)/8] = n;
    for (unsigned j = 0; j < n; ++j) name[j] = (uint8_t)(j*137+gate);
    unsigned inner = 1+varbytes(n)+n+1+varbytes(seconds);
    unsigned payload = 1+varbytes(inner)+inner;
    unsigned body = 1+varbytes(payload)+payload;
    unsigned total = varbytes(body)+body;
    unsigned target = 6;
    while ((1u<<target) < 40+total) ++target;
    s[HEAP/8] = BASE;
    s[SIZE/8] = CAP;
    s[USED/8] = order <= 16 ? CAP - (1u<<order) : CAP;
    for (unsigned j = 0; j < 48; ++j) s[HEAD/8+j] = NIL;
    if (order <= 16) {
        s[HEAD/8+order] = 0;
        block(s,0)[0] = MARK+order;
        block(s,0)[1] = block(s,0)[2] = NIL;
    }
    s[peer/8] = (gate == 1 ? 2 : 1)*MARK + 9;
    s[(peer+72)/8] = gate == 2 ? 1 : 3;
    s[(peer+80)/8] = gate == 3 ? NIL : 1;
    s[1312/8] = 2048;
    s[720/8] = 16;
    s[(stream+88)/8] = s[(stream+96)/8] = tail;
    s[(stream+104)/8] = backlog;
    if (tail != NIL) {
        block(s,32768)[0] = 15;
        s[tail/8] = NIL;
    }
    memcpy(reference,arena,sizeof arena);
    out[1] = out[2] = 0;
    out[3] = payload; out[4] = 3; out[5] = body; out[8] = inner;
    if (order >= target && order <= 16) {
        uint8_t wire[288];
        unsigned j = putvar(wire,body);
        wire[j++] = 26;
        j += putvar(wire+j,payload);
        wire[j++] = 34;
        j += putvar(wire+j,inner);
        wire[j++] = 10;
        j += putvar(wire+j,n);
        memcpy(wire+j,name,n);
        j += n;
        wire[j++] = 24;
        j += putvar(wire+j,seconds);
        if (j != total) return 1;
        out[1] = 4112; out[2] = accept;
        uint64_t *first = block(r,0);
        first[0] = accept ? target : MARK+order;
        first[1] = first[2] = NIL;
        first[3] = total; first[4] = 0;
        memcpy(first+5,wire,total);
        for (unsigned i = target; i < order; ++ i) {
            uint64_t *other = block(r,1u<<i);
            other[0] = (accept ? MARK : 0)+ i;
            other[1] = other[2] = NIL;
            if (accept) r[HEAD/8+ i] = 1u<<i;
        }
        if (accept) {
            r[USED/8] += 1u<<target;
            r[HEAD/8+order] = NIL;
            r[(tail == NIL ? stream+88 : tail)/8] = 4112;
            r[(stream+96)/8] = 4112;
            r[(stream+104)/8] += total;
        }
    }
    return test_gs_send_prune(s,req+1) || memcmp(req,out,sizeof req) ||
        memcmp(arena,reference,sizeof arena);
}

int main(void) {
    const unsigned sizes[] = {0,1,16,17,18,80,81,82,120,121,122,123,124,125,126,127,128,129,200,201,202,255,256};
    unsigned count = 0;
    for (unsigned i = 0; i < sizeof sizes / sizeof sizes[0]; ++ i)
        for (unsigned order = 6; order <= 17; ++order)
            for (unsigned gate = 0; gate < 6; ++gate)
                for (unsigned tail = 0; tail < 2; ++tail) {
                    if (run(sizes[i],order,gate,tail)) {
                        fprintf(stderr,"prune case %u %u %u %u failed\n",sizes[i],order,gate,tail);
                        return 1;
                    }
                    ++count;
                }
    printf("PASS %u prune cases\n",count);
    return 0;
}
