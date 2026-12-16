#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_gs_rpc(uint64_t *, uint64_t *);

enum { WORDS = (2048 + (1<<17))/8 + 2 };
static uint64_t actual[WORDS], expected[WORDS], cases;

static unsigned varint(uint8_t *out, uint64_t value) {
    unsigned n = 0;
    do {
        uint8_t digit = value % 128;
        value /= 128;
        out[n++] = digit | (value ? 128 : 0);
    } while (value);
    return n;
}

static int check(unsigned top, unsigned order, unsigned mode, uint64_t length, uint64_t field) {
    uint8_t inner[11], prefix[21];
    inner[0] = (uint8_t)(8*field+2);
    unsigned inner_size = 1+varint(inner+1, length);
    uint64_t body = inner_size+length;
    unsigned outer = varint(prefix, body);
    memcpy(prefix+outer, inner, inner_size);
    uint64_t bytes = body+outer;
    const uint64_t start = 1992 + 8*mode, cap = UINT64_C(1)<<top;
    const uint64_t nil = UINT64_MAX, flag = UINT64_C(1)<<32;
    const uint64_t pos = order < top && mode == 1 ? cap/2 : 0;
    uint64_t req[] = {0xa711,0xcd11,0x7777,length,field,0xbbbb,0x701};
    memset(expected, 0x9d, sizeof expected);
    uint64_t *state = expected+1;
    state[1464/8] = start;
    state[1472/8] = cap;
    uint64_t *head = state+1592/8, *heap = state+start/8;
    for (unsigned i = 6; i <= top; i++) head[i] = nil;
    uint64_t used = cap;
    if (order <= top) {
        uint64_t *p = heap+pos/8;
        head[order] = pos;
        used -= UINT64_C(1)<<order;
        p[0] = flag+order;
        p[1] = p[2] = nil;
        if (mode == 2 && order < top) {
            p[1] = cap/2;
            uint64_t *other = heap+cap/16;
            other[0] = flag+order;
            other[1] = nil;
            other[2] = pos;
            used -= UINT64_C(1)<<order;
        }
    }
    state[1976/8] = used;
    memcpy(actual,expected,sizeof actual);
    unsigned need = 6;
    while (need <= top && bytes > (UINT64_C(1)<<need)-40) ++need;
    uint64_t result = 0;
    unsigned i = need;
    while (i <= top && head[i] == nil) ++i;
    if (i <= top) {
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
    }
    uint64_t place = 0;
    if (result) {
        place = result+24+outer+inner_size;
        memcpy((uint8_t *)state+result+24, prefix, outer+inner_size);
    }
    ++cases;
    return test_gs_rpc(actual+1,req+1) || req[0]!=0xa711 || req[1]!=result ||
        req[2]!=place || req[3]!=length || req[4]!=field || req[5]!=body || req[6]!=0x701 ||
        memcmp(actual,expected,sizeof actual);
}

int main(void) {
    const uint64_t sizes[] = {0,1,4,20,21,22,125,126,127,128,16380,16381,16383,16384,
                              65489,65490,65491,UINT64_C(1)<<32,UINT64_MAX-21};
    const unsigned fields[] = {1,2,3,10};
    for (unsigned top=16; top<=17; ++top)
        for (unsigned order=6; order<=top+1; ++order)
            for (unsigned mode=0; mode<3; ++mode)
                for (unsigned i=0; i<sizeof sizes/sizeof *sizes; ++i)
                    for (unsigned j=0; j<sizeof fields/sizeof *fields; ++j)
                        if (check(top,order,mode,sizes[i],fields[j])) {
                            fprintf(stderr,"gs-rpc mismatch %u %u %u %u %u\n",top,order,mode,i,j);
                            return 1;
                        }
    printf("PASS %llu gs-rpc cases\n",(unsigned long long)cases);
    return 0;
}
