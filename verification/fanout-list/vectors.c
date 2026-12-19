#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_fanout_list(const uint64_t *, uint64_t *, uint64_t *,
                                 uint32_t *, uint64_t *, uint64_t *);

struct sample { unsigned first, count, seed, order[16]; };
#define V(a,b,c,...) {a,b,c,{__VA_ARGS__}},
static const struct sample cases[] = {
#include "cases.inc"
};
#undef V

static _Alignas(8) uint32_t list[65540], want[65540];
static uint64_t peers[34*23], saved[34*23], column[34*24], updated[34*24];

static int check(const struct sample *v, unsigned mode) {
    unsigned n = v->count, c = v->seed, count = 2*n+2, stride = 8*(1+c%3);
    unsigned degree = mode == 0 ? 0 : mode == 1 ? n/2 : mode == 2 ? n+1 : n;
    unsigned chosen = mode == 3 ? 1 : degree < n ? degree : n;
    uint64_t transfer[6] = {count,8*stride,degree,0,0,17+c+n};
    uint64_t result[6] = {chosen,8*stride,4,0,UINT64_C(0xfff0000000000000),17+c+n};
    uint64_t drbg[5], after[5], topic[57], final[57];
    memset(topic,0x97,sizeof topic);
    topic[37] = mode == 3;
    memcpy(final,topic,sizeof final);
    final[37] = chosen;
    final[38] = transfer[5];
    for (unsigned i=0; i<32; ++i)
        ((uint8_t *)drbg)[i] = (uint8_t)(c + 13*i*i + 59*i);
    drbg[4] = UINT64_MAX-c;
    memcpy(after,drbg,sizeof after);
    if (mode != 3 && n) after[4] += n-1;

    memset(peers,0x35,sizeof peers);
    memset(column,0x58,sizeof column);
    memset(list,0xc7,sizeof list);
    for (unsigned i=0; i<count; ++i) {
        peers[23*i] = UINT64_C(1)<<32;
        peers[23*i+9] = 2;
        peers[23*i+10] = 0;
        peers[23*i+20] = !(i%2) && i<2*n ? 0 : UINT64_C(0xbff0000000000000);
        column[stride*i] = mode == 3 && i == 1 ? 5 : 1;
        column[stride*i+2] = 0;
    }
    memcpy(saved,peers,sizeof saved);
    memcpy(updated,column,sizeof updated);
    memcpy(want,list,sizeof want);
    if (mode != 3) {
        for (unsigned j=0; j<n; ++j) want[2+j] = 2*v->order[j];
        for (unsigned j=0; j<chosen; ++j) updated[2*stride*v->order[j]] |= 4;
    }
    unsigned k = 0;
    for (unsigned i=0; i<count; ++i)
        if (updated[stride*i] & 4) want[2+k++] = i;
    if (k != chosen) return 1;
    if (test_fanout_list(peers,column,transfer,list+2,topic,drbg)) return 2;
    if (memcmp(transfer,result,sizeof transfer)) return 3;
    if (memcmp(final,topic,sizeof topic)) return 4;
    if (memcmp(drbg,after,sizeof drbg)) return 5;
    if (memcmp(saved,peers,sizeof saved)) return 6;
    if (memcmp(updated,column,sizeof updated)) return 7;
    if (memcmp(list,want,sizeof list)) return 8;
    return 0;
}

int main(void) {
    for (unsigned i=0; i<sizeof cases / sizeof cases[0]; ++i) {
        for (unsigned mode=0; mode<4; ++mode) {
            int rc = check(&cases[i],mode);
            if (rc) {
                fprintf(stderr,"fanout case %u mode %u failed at check %d\n",i,mode,rc);
                return rc;
            }
        }
    }
    puts("PASS FanoutList 408 cases");
    return 0;
}
