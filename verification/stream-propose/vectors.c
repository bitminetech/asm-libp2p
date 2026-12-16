#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_stream_propose(uint64_t *, const uint64_t *);

enum { WORDS = (4096 + (1<<17))/8 + 2 };
static uint64_t actual[WORDS], expected[WORDS], cases;

static int check(unsigned top, unsigned order, unsigned mode, uint64_t count) {
    const uint64_t start = 4096, cap = UINT64_C(1)<<top;
    const uint64_t nil = UINT64_MAX, flag = UINT64_C(1)<<32;
    const uint64_t pos = order+1 < top && mode == 1 ? cap/2 : 0;
    const uint64_t stream = 2048, tail = mode == 3 ? start+cap-512 : nil;
    unsigned gossip = count > 128, idx = count%3, flags = gossip ? (count-129)/3 : 0;
    unsigned version = flags > idx ? 1+flags-idx : 1;
    const uint64_t list = gossip ? 0 : start+cap-1024;
    const uint64_t entry = start+cap-1024+136*idx;
    if (gossip) count = 14;
    uint64_t req[] = {0xa711,stream,0x8672,0x701};
    uint8_t frame[136];
    uint64_t bytes = 0;
    frame[bytes++] = (uint8_t)(count+1);
    if (count+1 >= 128) frame[bytes++] = 1;
    memset(expected, 0x9d, sizeof expected);
    uint64_t *state = expected+1;
    state[1464/8] = start;
    state[1472/8] = cap;
    uint64_t *head = state+1592/8, *heap = state+start/8;
    for (unsigned i = 6; i <= top; i++) head[i] = nil;
    uint64_t used = cap;
    if (order < top) {
        uint64_t *p = heap+pos/8;
        head[order] = pos;
        used -= UINT64_C(1)<<order;
        p[0] = flag+order;
        p[1] = p[2] = nil;
        if (mode == 2 && order+1 < top) {
            p[1] = cap/2;
            uint64_t *other = heap+cap/16;
            other[0] = flag+order;
            other[1] = nil;
            other[2] = pos;
            used -= UINT64_C(1)<<order;
        }
    }
    state[1976/8] = used;
    uint64_t *row = state + stream/8;
    row[11] = row[12] = tail;
    row[13] = tail == nil ? 0 : 9;
    if (tail != nil) {
        uint64_t *old = state+tail/8;
        old[-2] = 6;
        old[0] = nil;
        old[1] = 9;
        old[2] = 0;
    }
    state[(520+640)/8] = flags >= 1;
    state[(520+688)/8] = flags >= 2;
    row[36] = list;
    row[38] = idx;
    char protocol[] = "/meshsub/1.1.0";
    protocol[11] = '0'+version;
    if (list) state[list/8-2] = 9;
    state[entry/8] = count;
    for (uint64_t j=0; j<count; ++j) {
        uint8_t c = (uint8_t)(j*37+mode);
        ((uint8_t *)state)[entry+8+j] = c;
        frame[bytes++] = gossip ? (uint8_t)protocol[j] : c;
    }
    frame[bytes++] = 10;
    memcpy(actual,expected,sizeof actual);
    unsigned need = 6;
    while (need <= top && bytes > (UINT64_C(1)<<need)-40) ++need;
    uint64_t result = 0;
    unsigned i = need;
    while (i <= top && head[i] == nil) ++i;
    if (bytes && i <= top) {
        uint64_t at = head[i], *p = heap+at/8;
        head[i] = p[1];
        if (p[1] != nil) heap[p[1]/8+2] = nil;
        while (i > need) {
            --i;
            uint64_t upper = at + (UINT64_C(1)<<i);
            head[i] = upper;
            heap[upper/8] = flag+i;
            heap[upper/8+1] = heap[upper/8+2] = nil;
        }
        p[0] = need;
        p[2] = nil;
        p[3] = bytes;
        p[4] = 0;
        state[1976/8] += UINT64_C(1)<<need;
        result = start+at+16;
        if (tail != nil) state[tail/8] = result;
        else row[11] = result;
        row[12] = result;
        row[13] += bytes;
        memcpy(p+5,frame,bytes);
    }
    ++cases;
    return test_stream_propose(actual+1,req+1) != !result ||
        req[0]!=0xa711 || req[1]!=stream || req[2]!=0x8672 || req[3]!=0x701 ||
        memcmp(actual,expected,sizeof actual);
}

int main(void) {
    for (unsigned top=16; top<=17; ++top)
        for (unsigned order=6; order<=top; ++order)
            for (unsigned mode=0; mode<4; ++mode)
                for (unsigned n=0; n<=137; ++n)
                    if (check(top,order,mode,n)) {
                        fprintf(stderr,"stream-propose mismatch %u %u %u %u\n",top,order,mode,n);
                        return 1;
                    }
    printf("PASS %llu stream-propose cases\n",(unsigned long long)cases);
    return 0;
}
