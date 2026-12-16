#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_add_from_list(void *, const uint64_t *, const uint32_t *);

enum { BASE = 8192, CAP = 65536, HEAP = 1464, SIZE = 1472, HEAD = 1592, USED = 1976 };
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

static int run(unsigned n, unsigned order, unsigned gate, unsigned chained, unsigned count) {
    const unsigned stream = 2416;
    const unsigned pi = (n + gate) % 4, ti = (order + chained) % 4;
    const unsigned peer = 3072 + pi * 184, topic = 4096 + ti * 456;
    const uint64_t flags = gate % 2 ? UINT64_MAX - 2 : 0;
    const uint64_t now = chained ? UINT64_MAX - n : n;
    const uint64_t mesh = (gate + order) % (5-count);
    const uint64_t backlog = gate == 4 ? 17 : gate == 5 ? 16 : 0;
    const int accept = gate == 0 || gate == 5;
    const uint64_t tail = chained && order < 16 ? 40976 : NIL;
    uint64_t req[] = {MARK, ti, count, now, NIL}, original[5];
    uint32_t ids[] = {0x11223344, 8, 9, 10, 11, 0xabcdef01}, saved[6];
    memcpy(original, req, sizeof req);
    memset(arena, 0x5a, sizeof arena);
    s[1328/8] = 3072;
    s[1344/8] = 4096;
    s[1352/8] = 4;
    s[1360/8] = 6144;
    for (unsigned i = 0; i < count; ++i) {
        unsigned id = (pi + count - 1 - i) % 4;
        ids[1+i] = id;
        s[(6144 + (id * 4 + ti) * 64)/8] = flags;
        /* Earlier peers have stale handles, so their messages are recycled. */
        s[(3072 + id * 184)/8] = 2*MARK + 9;
    }
    memcpy(saved, ids, sizeof ids);
    s[(topic+288)/8] = mesh;
    uint8_t *name = (uint8_t *)s + topic+32;
    s[(topic+16)/8] = n;
    for (unsigned j = 0; j < n; ++j) name[j] = (uint8_t)(j*137+gate);
    unsigned inner = 1+varbytes(n)+n;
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
    for (unsigned i = 0; i < count; ++i) {
        unsigned cell = 6144 + (ids[1+i] * 4 + ti) * 64;
        r[cell/8] = flags | 2;
        r[(cell+8)/8] = now;
    }
    r[(topic+288)/8] = mesh + count;
    if (count && order >= target && order <= 16) {
        uint8_t wire[288];
        unsigned j = putvar(wire,body);
        wire[j++] = 26;
        j += putvar(wire+j,payload);
        wire[j++] = 26;
        j += putvar(wire+j,inner);
        wire[j++] = 10;
        j += putvar(wire+j,n);
        memcpy(wire+j,name,n);
        if (j+n != total) return 1;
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
            r[(tail == NIL ? stream+88 : tail)/8] = 8208;
            r[(stream+96)/8] = 8208;
            r[(stream+104)/8] += total;
        }
    }
    return test_add_from_list(s,req+1,ids+1) || memcmp(req,original,sizeof req) ||
        memcmp(ids,saved,sizeof ids) ||
        memcmp(arena,reference,sizeof arena);
}

int main(void) {
    const unsigned sizes[] = {0,1,16,17,18,80,81,82,120,121,122,123,124,125,126,127,128,129,200,201,202,255,256};
    unsigned count = 0;
    for (unsigned i = 0; i < sizeof sizes / sizeof sizes[0]; ++ i)
        for (unsigned order = 6; order <= 17; ++order)
            for (unsigned gate = 0; gate < 6; ++gate)
                for (unsigned tail = 0; tail < 2; ++tail)
                    for (unsigned length = 0; length <= 4; ++length) {
                        if (run(sizes[i],order,gate,tail,length)) {
                            fprintf(stderr,"mesh list case %u %u %u %u length %u failed\n",sizes[i],order,gate,tail,length);
                            return 1;
                        }
                        ++count;
                    }
    printf("add-from-list: %u cases passed\n",count);
    return 0;
}
