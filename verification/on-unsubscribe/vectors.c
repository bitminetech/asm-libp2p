#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_on_unsubscribe(const uint64_t *, void *, const uint64_t *);

enum { BASE = 8192, CAP = 65536, HEAP = 1464, SIZE = 1472, HEAD = 1592, USED = 1976 };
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

enum { PEERS = 3072, TOPICS = 4096, MATRIX = 6144, STREAM = 2416 };

static void enqueue(const uint8_t *name, unsigned n, unsigned prune, unsigned order) {
    const unsigned inner = 3 + varbytes(n) + n;
    const unsigned payload = prune ? 1 + varbytes(inner) + inner : inner;
    const unsigned body = 1 + varbytes(payload) + payload;
    uint64_t *first = block(r,0);
    uint8_t *wire = (uint8_t *)(first+5);
    unsigned j = putvar(wire,body);
    wire[j++] = prune ? 26 : 10;
    j += putvar(wire+j,payload);
    if (prune) {
        wire[j++] = 34;
        j += putvar(wire+j,inner);
        wire[j++] = 10;
    } else {
        wire[j++] = 8;
        wire[j++] = 0;
        wire[j++] = 18;
    }
    j += putvar(wire+j,n);
    memcpy(wire+j,name,n);
    j += n;
    if (prune) { wire[j++] = 24; wire[j++] = 2; }
    unsigned target = 6;
    while ((1u<<target) < 40+j) ++target;
    for (unsigned k=target; k<order; ++k) {
        uint64_t *other = block(r,1u<<k);
        other[0] = MARK+k;
        other[1] = other[2] = NIL;
        r[HEAD/8+k] = 1u<<k;
    }
    first[0] = target;
    first[1] = first[2] = NIL;
    first[3] = j;
    first[4] = 0;
    r[USED/8] = CAP - (1u<<order) + (1u<<target);
    r[HEAD/8+order] = NIL;
    r[(STREAM+88)/8] = r[(STREAM+96)/8] = BASE+16;
    r[(STREAM+104)/8] = j;
}

static int run(unsigned n, unsigned mode, unsigned mask, unsigned storage) {
    uint64_t event[37] = {MARK, 14, 0, 0}, copy[37], now[] = {NIL,8192,NIL};
    const unsigned peers = mode == 3 ? 0 : 4;
    const unsigned count = mode == 4 ? 0 : 4;
    const unsigned hit = mode == 5 ? 0 : 2;
    const unsigned topic = TOPICS + hit*456;
    const unsigned flags = mode == 2 ? 12 : mode == 6 ? 15 : 13;
    const unsigned used = count && mode != 1 && (flags & 1);
    unsigned order = 6;
    while ((1u<<order) < 40+12+n) ++order;
    event[2] = n;
    uint8_t *name = (uint8_t *)(event+3);
    for (unsigned i=0; i<n; ++i) name[i] = (uint8_t)(137*i);
    memcpy(copy,event,sizeof copy);
    memset(arena,0,sizeof arena);
    arena[0] = arena[(BASE+CAP)/8+1] = MARK;
    s[HEAP/8] = BASE;
    s[SIZE/8] = CAP;
    s[USED/8] = storage ? CAP - (1u<<order) : CAP;
    for (unsigned j=0; j<48; ++j) s[HEAD/8+j] = NIL;
    if (storage) {
        s[HEAD/8+order] = 0;
        block(s,0)[0] = MARK+order;
        block(s,0)[1] = block(s,0)[2] = NIL;
    }
    s[1312/8] = 2048;
    s[720/8] = 16;
    s[840/8] = 1001;
    s[920/8] = 1;
    s[1328/8] = PEERS;
    s[1336/8] = peers;
    s[1344/8] = TOPICS;
    s[1352/8] = count;
    s[1360/8] = MATRIX;
    s[(STREAM+88)/8] = s[(STREAM+96)/8] = NIL;
    for (unsigned i=0; i<count; ++i) {
        unsigned t = TOPICS + 456*i;
        s[t/8] = i != 1;
        s[(t+8)/8] = flags;
        s[(t+16)/8] = n;
        uint8_t *dest = (uint8_t *)s+t+32;
        memcpy(dest,name,n);
        if (mode == 1 || (i == 0 && hit)) dest[n-1] ^= 1;
        if (mode == 0 && !i) s[(t+16)/8] = n-1;
    }
    s[(topic+392)/8] = UINT64_C(0x3ff0000000000000);
    s[(topic+296)/8] = mode == 7;
    s[(topic+312)/8] = mode == 8;
    for (unsigned j=0; j<peers; ++j) {
        const unsigned peer = PEERS+j*184;
        const unsigned cell = MATRIX+64*(j*4+hit);
        s[peer/8] = (j == 2 ? MARK : 2*MARK)+9;
        s[(peer+72)/8] = 3;
        s[(peer+80)/8] = 1;
        s[cell/8] = 8 + 2*((mask>>j)&1);
        s[(cell+16)/8] = j % 2 ? NIL : 5;
        s[(topic+288)/8] += (mask>>j)&1;
    }
    memcpy(reference,arena,sizeof arena);
    if (used) {
        r[(topic+8)/8] &= ~UINT64_C(13);
        for (unsigned j=0; j<peers; ++j) if ((mask>>j)&1) {
            const unsigned cell = MATRIX+64*(j*4+hit);
            r[cell/8] &= ~UINT64_C(2);
            if (mode == 6) r[(cell+40)/8] = UINT64_C(0x3ff0000000000000);
            if (j%2 == 0) r[(cell+16)/8] = 9193;
            --r[(topic+288)/8];
        }
        if (storage && peers) {
            /* A rejected PRUNE frees the node but leaves its payload in storage. */
            if (mask) enqueue(name,n,1,order);
            if (!(mask&4)) enqueue(name,n,0,order);
        }
        if (!(r[(topic+8)/8] | r[(topic+296)/8] | r[(topic+312)/8])) r[topic/8] = 0;
    }
    if (test_on_unsubscribe(event,s,now+1) || memcmp(copy,event,sizeof copy)
        || now[0] != NIL || now[1] != 8192 || now[2] != NIL) return 1;
    for (unsigned j=0; j<sizeof arena/8; ++j) if (arena[j] != reference[j]) {
        fprintf(stderr,"offset %d expected %llx got %llx\n",(int)(8*j)-8,
            (unsigned long long)reference[j],(unsigned long long)arena[j]);
        return 1;
    }
    return 0;
}

int main(void) {
    const unsigned sizes[] = {1, 7, 12, 16, 127, 128, 255, 256};
    for (unsigned i=0; i<sizeof sizes/sizeof sizes[0]; ++i)
        for (unsigned m=0; m<9; ++m)
            for (unsigned b=0; b<16; ++b)
                for (unsigned a=0; a<2; ++a)
                    if (run(sizes[i],m,b,a)) {
                        fprintf(stderr,"unsubscribe failure %u %u %u %u\n",sizes[i],m,b,a);
                        return 1;
                    }
    puts("PASS OnUnsubscribe 2304 cases");
    return 0;
}
