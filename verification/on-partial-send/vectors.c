#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_on_partial_send(void *, uint64_t *, const void *);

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

static uint64_t digest(const unsigned char *p, unsigned n) {
    uint64_t h = UINT64_C(14695981039346656037);
    while (n--) h = (h ^ *p++) * UINT64_C(1099511628211);
    return h;
}

static int run(unsigned mode, unsigned meta, unsigned n, unsigned order, unsigned gate, unsigned chained, unsigned len) {
    const unsigned stream = 2416, peer = 3072;
    const uint64_t backlog = gate == 4 ? 17 : gate == 5 ? 16 : 0;
    const int accept = gate == 0 || gate == 5;
    const uint64_t tail = chained && order < 16 ? 36880 : NIL;
    const unsigned group = chained ? 128 : 0;
    const unsigned go = mode < 3 && gate != 1;
    const unsigned include = mode == 0 && len;
    const unsigned emit = go && (include || meta);
    const unsigned group_at = 56 + ((n+7)&~7u);
    const unsigned meta_at = group_at + group;
    const unsigned msg_at = meta_at + ((meta+7)&~7u);
    uint64_t req[77], out[77], event[200], input[200];
    memset(req, 0x63, sizeof req);
    uint64_t *q = req+1;
    q[0]=n;
    q[34]=((uint64_t)(mode == 5 ? 8 : 9)<<32) | (mode == 6);
    q[35]=len;
    q[36]=meta;
    for (unsigned full=0; full<2; ++full) {
        unsigned pos = (full ? 56 : 37)+6;
        q[pos++] = 10; q[pos++] = n; q[pos++] = 56;
        q[pos++] = 18; q[pos++] = group; q[pos++] = group_at;
        if (full) {
            q[pos++] = 26; q[pos++] = len; q[pos++] = msg_at;
        }
        if (meta) {
            q[pos++] = 34; q[pos++] = meta; q[pos++] = meta_at;
        }
        q[pos] = 0;
    }
    memset(arena, 0x5a, sizeof arena);
    memset(event, 0xa7, sizeof event);
    uint8_t *data = (uint8_t *)event;
    for (unsigned j = 0; j < n; ++j) data[56+j] = (uint8_t)(j*137+gate);
    for (unsigned j = 0; j < group; ++j) data[group_at+j] = (uint8_t)(j*37+order);
    for (unsigned j = 0; j < meta; ++j) data[meta_at+j] = (uint8_t)(j*79+n);
    for (unsigned j = 0; j < len; ++j) data[msg_at+j] = (uint8_t)(j*41+n);
    event[2]=q[34]; event[3]=n; event[4]=group; event[5]=meta; event[6]=len;
    memcpy(input,event,sizeof input);
    memcpy(q+2,data+56,n);
    q[1]=digest(data+56,n);
    memcpy(out,req,sizeof req);
    s[1216/8]=mode != 3;
    s[1328/8]=peer; s[1336/8]=1;
    s[1344/8]=3264; s[1352/8]=1; s[1360/8]=3744;
    uint64_t *topic=s+3264/8;
    topic[0]=1; topic[1]=1; topic[2]=n; topic[3]=q[1];
    memcpy(topic+4,data+56,n);
    if(mode == 2) ((unsigned char *)(topic+4))[n-1]^=1;
    s[3744/8]=mode == 1 ? 1 : 9;
    if(!include) len=0;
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
    s[(peer+72)/8] = (gate == 2 ? 1 : 3) | (mode == 4 ? 0 : 64);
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
    if (emit) {
        uint64_t *selected = out+(include ? 57 : 38);
        selected[5]=peer;
        selected[0] = selected[1] = 0;
        selected[2] = payload; selected[3] = 10; selected[4] = body;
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
            memcpy(wire+j,data+group_at,group);
            j += group;
            if (len) {
                wire[j++] = 26;
                j += putvar(wire+j,len);
                memcpy(wire+j,data+msg_at,len);
                j += len;
            }
            if (meta) {
                wire[j++] = 34;
                j += putvar(wire+j,meta);
                memcpy(wire+j,data+meta_at,meta);
                j += meta;
            }
            if (j != total) return 1;
            selected[0] = 4112; selected[1] = accept;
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
    }
    return test_on_partial_send(s,req+1,event) || memcmp(event,input,sizeof input) || memcmp(req,out,sizeof req) ||
        memcmp(arena,reference,sizeof arena);
}

int main(void) {
    unsigned count = 0;
    const unsigned sizes[] = {1,127,128,256};
    for (unsigned i = 0; i < 4; ++i)
        for (unsigned mode = 0; mode < 7; ++mode)
            for (unsigned gate = 0; gate < 6; ++gate)
                for (unsigned k = 0; k < 3; ++k)
                    for (unsigned j = 0; j < 8; ++j) {
                        if (run(mode, j&1 ? 127 : 0, sizes[i], k==0 ? 6 : k==1 ? 15 : 17,
                                gate, (j>>1)&1, j&4 ? 1024 : 0)) {
                            fprintf(stderr,"on-partial-send case %u failed\n",count);
                            return 1;
                        }
                        ++count;
                    }
    printf("on-partial-send: %u cases passed\n",count);
    return 0;
}
