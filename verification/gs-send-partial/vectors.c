#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_gs_send_partial(void *, uint64_t *, const void *);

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
    const unsigned group = chained ? 128 : 0, meta = gate % 2 ? 0 : 127;
    uint64_t req[21] = {MARK, 11, 12, 13, 14, 15, peer, 10, n, 56, 18, group, 312};
    uint64_t out[21], event[200], input[200];
    unsigned pos = 13;
    if (len) {
        req[pos++] = 26;
        req[pos++] = len;
        req[pos++] = 568;
    }
    if (meta) {
        req[pos++] = 34;
        req[pos++] = meta;
        req[pos++] = 440;
    }
    req[pos] = 0;
    for (++pos; pos < 21; ++pos) req[pos] = NIL;
    memcpy(out, req, sizeof req);
    memset(arena, 0x5a, sizeof arena);
    memset(event, 0xa7, sizeof event);
    uint8_t *data = (uint8_t *)event;
    for (unsigned j = 0; j < n; ++j) data[56+j] = (uint8_t)(j*137+gate);
    for (unsigned j = 0; j < group; ++j) data[312+j] = (uint8_t)(j*37+order);
    for (unsigned j = 0; j < meta; ++j) data[440+j] = (uint8_t)(j*79+n);
    for (unsigned j = 0; j < len; ++j) data[568+j] = (uint8_t)(j*41+n);
    memcpy(input,event,sizeof input);
    unsigned payload = 1+varbytes(n)+n+1+varbytes(group)+group+
        (len ? 1+varbytes(len)+len : 0)+(meta ? 1+varbytes(meta)+meta : 0);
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
    out[3] = payload; out[4] = 10; out[5] = body;
    if (order >= target && order <= 16) {
        uint8_t wire[1600];
        unsigned j = putvar(wire,body);
        wire[j++] = 82;
        j += putvar(wire+j,payload);
        wire[j++] = 10;
        j += putvar(wire+j,n);
        memcpy(wire+j,data+56,n);
        j += n;
        wire[j++] = 18;
        j += putvar(wire+j,group);
        memcpy(wire+j,data+312,group);
        j += group;
        if (len) {
            wire[j++] = 26;
            j += putvar(wire+j,len);
            memcpy(wire+j,data+568,len);
            j += len;
        }
        if (meta) {
            wire[j++] = 34;
            j += putvar(wire+j,meta);
            memcpy(wire+j,data+440,meta);
            j += meta;
        }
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
    return test_gs_send_partial(s,req+1,event) || memcmp(event,input,sizeof input) || memcmp(req,out,sizeof req) ||
        memcmp(arena,reference,sizeof arena);
}

int main(void) {
    const unsigned sizes[] = {1,16,17,116,117,118,119,120,121,122,123,124,125,126,127,128,129,255,256};
    const unsigned lengths[] = {0,1,120,126,127,128,255,256,1024};
    unsigned count = 0;
    for (unsigned i = 0; i < sizeof sizes / sizeof sizes[0]; ++ i)
        for (unsigned order = 6; order <= 17; ++order)
            for (unsigned gate = 0; gate < 6; ++gate)
                for (unsigned tail = 0; tail < 2; ++tail)
                    for (unsigned z = 0; z < sizeof lengths / sizeof lengths[0]; ++z) {
                        if (run(sizes[i],order,gate,tail,lengths[z])) {
                            fprintf(stderr,"partial case %u %u %u %u %u failed\n",sizes[i],order,gate,tail,lengths[z]);
                            return 1;
                        }
                        ++count;
                    }
    printf("PASS %u partial cases\n",count);
    return 0;
}
