#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_gs_send_msg(void *, uint64_t *);

enum { BASE = 4096, CAP = 65536, HEAP = 1464, SIZE = 1472, HEAD = 1592, USED = 1976 };
#define NIL UINT64_MAX
#define MARK (UINT64_C(1) << 32)

static uint64_t arena[(BASE+CAP)/8+2], reference[(BASE+CAP)/8+2];
static uint64_t *const s = arena+1;
static uint64_t *const r = reference+1;

static uint64_t *block(uint64_t *state, unsigned off) {
    return state + (BASE + off)/8;
}

static unsigned varbytes(unsigned n) { return n < 128 ? 1 : 2; }

static unsigned putvar(uint8_t *p, unsigned n) {
    if (n < 128) { *p = (uint8_t)n; return 1; }
    p[0] = (uint8_t)(n | 128);
    p[1] = (uint8_t)(n >> 7);
    return 2;
}

static int run(unsigned n, unsigned order, unsigned gate, unsigned chained, unsigned len) {
    const unsigned stream = 2416, peer = 3072;
    const uint64_t backlog = gate == 4 ? 17 : gate == 5 ? 16 : 0;
    const int accept = gate == 0 || gate == 5;
    const uint64_t tail = chained && order < 16 ? 36880 : NIL;
    const unsigned off = BASE+32768+128;
    uint64_t req[] = {MARK, 11, 12, 13, 14, 15, peer, 3584, len, off, NIL}, out[11];
    memcpy(out, req, sizeof req);
    memset(arena, 0x5a, sizeof arena);
    uint8_t *name = (uint8_t *)s + 3584+32;
    s[(3584+16)/8] = n;
    for (unsigned j = 0; j < n; ++j) name[j] = (uint8_t)(j*137+gate);
    uint8_t *content = (uint8_t *)s + off;
    for (unsigned j = 0; j < len; ++j) content[j] = (uint8_t)(j*41+n);
    unsigned payload = 1+varbytes(len)+len+1+varbytes(n)+n;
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
    out[3] = payload; out[4] = 2; out[5] = body;
    if (order >= target && order <= 16) {
        uint8_t wire[1600];
        unsigned j = putvar(wire,body);
        wire[j++] = 18;
        j += putvar(wire+j,payload);
        wire[j++] = 18;
        j += putvar(wire+j,len);
        memcpy(wire+j,content,len);
        j += len;
        wire[j++] = 34;
        j += putvar(wire+j,n);
        memcpy(wire+j,name,n);
        if (j+n != total) return 1;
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
    return test_gs_send_msg(s,req+1) || memcmp(req,out,sizeof req) ||
        memcmp(arena,reference,sizeof arena);
}

int main(void) {
    const unsigned sizes[] = {0,1,16,17,18,80,81,82,120,121,122,123,124,125,126,127,128,129,200,201,202,255,256};
    const unsigned lengths[] = {0,1,120,126,127,128,255,256,1024};
    unsigned count = 0;
    for (unsigned i = 0; i < sizeof sizes / sizeof sizes[0]; ++ i)
        for (unsigned order = 6; order <= 17; ++order)
            for (unsigned gate = 0; gate < 6; ++gate)
                for (unsigned tail = 0; tail < 2; ++tail)
                    for (unsigned z = 0; z < sizeof lengths / sizeof lengths[0]; ++z) {
                        if (order == 16 && lengths[z] != 0) continue;
                        if (run(sizes[i],order,gate,tail,lengths[z])) {
                            fprintf(stderr,"message case %u %u %u %u %u failed\n",sizes[i],order,gate,tail,lengths[z]);
                            return 1;
                        }
                        ++count;
                    }
    printf("PASS %u message cases\n",count);
    return 0;
}
