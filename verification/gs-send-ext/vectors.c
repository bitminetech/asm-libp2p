#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_gs_send_ext(void *, uint64_t *);

enum { BASE = 4096, CAP = 65536, HEAP = 1464, SIZE = 1472, HEAD = 1592, USED = 1976 };
#define NIL UINT64_MAX
#define MARK (UINT64_C(1) << 32)

static uint64_t arena[(BASE+CAP)/8+2], reference[(BASE+CAP)/8+2];
static uint64_t *const s = arena+1;
static uint64_t *const r = reference+1;

static uint64_t *block(uint64_t *state, unsigned off) {
    return state + (BASE + off)/8;
}

static int run(uint64_t enabled, unsigned order, unsigned gate, unsigned chained) {
    const unsigned stream = 2416, peer = 3072;
    const uint64_t backlog = gate == 4 ? 17 : gate == 5 ? 16 : 0;
    const int accept = gate == 0 || gate == 5;
    const uint64_t tail = chained && order < 16 ? 36880 : NIL;
    uint64_t req[] = {MARK, 11, 12, 13, 14, 15, peer, NIL}, out[8];
    memcpy(out, req, sizeof req);
    memset(arena, 0x5a, sizeof arena);
    s[1216/8] = enabled;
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
    if (enabled) {
        out[1] = out[2] = 0;
        out[3] = 4; out[4] = 3; out[5] = 6;
    }
    if (enabled && order <= 16) {
        static const uint8_t wire[] = {6,26,4,50,2,80,1};
        out[1] = 4112; out[2] = accept;
        uint64_t *first = block(r,0);
        first[0] = accept ? 6 : MARK+order;
        first[1] = first[2] = NIL;
        first[3] = 7; first[4] = 0;
        memcpy(first+5,wire,sizeof wire);
        for (unsigned i = 6; i < order; ++ i) {
            uint64_t *other = block(r,1u<<i);
            other[0] = (accept ? MARK : 0)+ i;
            other[1] = other[2] = NIL;
            if (accept) r[HEAD/8+ i] = 1u<<i;
        }
        if (accept) {
            r[USED/8] += 64;
            r[HEAD/8+order] = NIL;
            r[(tail == NIL ? stream+88 : tail)/8] = 4112;
            r[(stream+96)/8] = 4112;
            r[(stream+104)/8] += 7;
        }
    }
    return test_gs_send_ext(s,req+1) || memcmp(req,out,sizeof req) ||
        memcmp(arena,reference,sizeof arena);
}

int main(void) {
    const uint64_t flags[] = {0,1,2,NIL};
    unsigned count = 0;
    for (unsigned i = 0; i < 4; ++ i)
        for (unsigned order = 6; order <= 17; ++order)
            for (unsigned gate = 0; gate < 6; ++gate)
                for (unsigned tail = 0; tail < 2; ++tail) {
                    if (run(flags[i],order,gate,tail)) {
                        fprintf(stderr,"extension case %u %u %u %u failed\n",i,order,gate,tail);
                        return 1;
                    }
                    ++count;
                }
    printf("PASS %u extension cases\n",count);
    return 0;
}
