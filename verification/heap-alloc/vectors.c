#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_heap_alloc(uint64_t *, const uint64_t *, uint64_t *);

enum { WORDS = (2048 + (1<<17))/8 + 2 };
static uint64_t actual[WORDS], expected[WORDS], cases;

static int check(unsigned top, unsigned order, unsigned mode, uint64_t bytes) {
    const uint64_t start = 1992 + 8*mode, cap = UINT64_C(1)<<top;
    const uint64_t nil = UINT64_MAX, flag = UINT64_C(1)<<32;
    const uint64_t pos = order < top && mode == 1 ? cap/2 : 0;
    uint64_t req[] = {0xa711,bytes,0x701}, out[] = {0xb123,0xcd11,0x456};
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
    while (need <= top && bytes > (UINT64_C(1)<<need)-16) ++need;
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
        state[1976/8] += UINT64_C(1)<<need;
        result = start+at+16;
    }
    ++cases;
    return test_heap_alloc(actual+1,req+1,out+1) || out[1]!=result ||
        out[0]!=0xb123 || out[2]!=0x456 || req[0]!=0xa711 || req[1]!=bytes ||
        req[2]!=0x701 || memcmp(actual,expected,sizeof actual);
}

int main(void) {
    for (unsigned top=16; top<=17; ++top)
        for (unsigned order=6; order<=top+1; ++order)
            for (unsigned mode=0; mode<3; ++mode)
                for (unsigned j=6; j<=top; ++j) {
                    uint64_t n = (UINT64_C(1)<<j)-16;
                    const uint64_t sizes[] = {0,1,n-1,n,n+1,UINT64_MAX-15,UINT64_MAX};
                    for (unsigned i=0; i<sizeof sizes/sizeof *sizes; ++i)
                        if (check(top,order,mode,sizes[i])) {
                            fprintf(stderr,"heap-alloc mismatch %u %u %u %u %u\n",top,order,mode,j,i);
                            return 1;
                        }
                }
    printf("PASS %llu heap-alloc cases\n",(unsigned long long)cases);
    return 0;
}
