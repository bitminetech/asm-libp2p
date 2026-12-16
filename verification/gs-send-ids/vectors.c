#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_gs_send_ids(void *, uint64_t *);

enum { BASE = 4096, CAP = 65536, HEAP = 1464, SIZE = 1472, HEAD = 1592, USED = 1976 };
#define NIL UINT64_MAX
#define MARK (UINT64_C(1) << 32)

static uint64_t arena[(BASE+CAP)/8+2], reference[(BASE+CAP)/8+2];
static uint64_t *const s = arena+1;
static uint64_t *const r = reference+1;

static uint64_t *block(uint64_t *state, unsigned off) {
    return state + (BASE + off)/8;
}

static unsigned varbytes(unsigned n) { return n < 128 ? 1 : n < 16384 ? 2 : 3; }

static unsigned putvar(uint8_t *p, unsigned n) {
    unsigned i = 0;
    while (n >= 128) {
        p[i++] = (uint8_t)(n | 128);
        n >>= 7;
    }
    p[i++] = (uint8_t)n;
    return i;
}

static int run(unsigned kind, unsigned order, unsigned gate, unsigned chained,
               unsigned n, unsigned count, unsigned len) {
    const unsigned stream = 2416, peer = 3072;
    const uint64_t backlog = gate == 4 ? 17 : gate == 5 ? 16 : 0;
    const int accept = gate == 0 || gate == 5;
    const uint64_t tail = chained && order < 16 ? 36880 : NIL;
    const unsigned inner = (kind == 1 ? 1+varbytes(n)+n : 0)+count*(len+2);
    const unsigned payload = 1+varbytes(inner)+inner;
    static uint64_t req[24591], out[24591];
    memset(req, 0xa7, sizeof req);
    req[0] = MARK;
    req[6] = peer;
    req[7] = kind*8+2;
    req[8] = inner;
    req[9] = 0;
    unsigned pos = 10;
    if (kind == 1) {
        req[pos++] = 10;
        req[pos++] = n;
        req[pos++] = 3328;
    }
    for (unsigned i = 0; i < count; ++i) {
        req[pos++] = kind == 1 ? 18 : 10;
        req[pos++] = len;
        req[pos++] = 3601+(i%7)*33;
    }
    req[pos] = 0;
    memcpy(out, req, sizeof req);
    memset(arena, 0x5a, sizeof arena);
    uint8_t *data = (uint8_t *)s;
    for (unsigned j = 0; j < n; ++j) data[3328+j] = (uint8_t)(j*137+gate);
    for (unsigned i = 0; i < 7; ++i)
        for (unsigned j = 0; j < len; ++j)
            data[3601+i*33+j] = (uint8_t)(j*41+i);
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
    out[3] = payload; out[4] = 3; out[5] = body;
    if (order >= target && order <= 16) {
        static uint8_t wire[CAP];
        unsigned j = putvar(wire,body);
        wire[j++] = 26;
        j += putvar(wire+j,payload);
        wire[j++] = (uint8_t)(kind*8+2);
        j += putvar(wire+j,inner);
        if (kind == 1) {
            wire[j++] = 10;
            j += putvar(wire+j,n);
            memcpy(wire+j,data+3328,n);
            j += n;
        }
        for (unsigned i = 0; i < count; ++i) {
            wire[j++] = kind == 1 ? 18 : 10;
            wire[j++] = (uint8_t)len;
            memcpy(wire+j,data+3601+(i%7)*33,len);
            j += len;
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
    return test_gs_send_ids(s,req+1) || memcmp(req,out,sizeof req) ||
        memcmp(arena,reference,sizeof arena);
}

int main(void) {
    const unsigned kinds[] = {1,2,5};
    const unsigned topics[] = {0,1,119,120,121,122,123,124,125,126,127,128,256};
    const unsigned counts[] = {1,2,4,41,42,43,127};
    unsigned cases = 0;
    for (unsigned i = 0; i < 3; ++i)
        for (unsigned order = 6; order <= 17; ++order)
            for (unsigned gate = 0; gate < 6; ++gate)
                for (unsigned tail = 0; tail < 2; ++tail)
                    for (unsigned z = 0; z < 7; ++z)
                        for (unsigned m = 0; m < (i ? 1u : 13u); ++m) {
                            unsigned len = (z+gate)%2 ? 32 : 1;
                            if (run(kinds[i],order,gate,tail,topics[m],counts[z],len)) {
                                fprintf(stderr,"control %u %u %u %u %u %u failed\n",
                                        kinds[i],order,gate,tail,topics[m],counts[z]);
                                return 1;
                            }
                            ++cases;
                        }
    for (unsigned i = 0; i < 3; ++i)
        for (unsigned len = 1; len <= 32; len += 31) {
            if (run(kinds[i],16,0,0,i ? 0 : 256,8192,len)) return 1;
            ++cases;
        }
    printf("PASS %u control cases\n",cases);
    return 0;
}
