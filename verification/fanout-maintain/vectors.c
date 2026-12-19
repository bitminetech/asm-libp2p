#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_fanout_maintain(const uint64_t *, uint64_t *, uint64_t *,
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
    unsigned n = v->count, c = v->seed, count = n+3, stride = 8*(1+c%3);
    unsigned degree = mode == 0 ? 0 : mode == 1 ? 1 : mode == 2 ? 1+n/2 : n+2;
    unsigned expired = mode >= 4 && mode <= 6, keep = !expired && mode != 7;
    unsigned refill = !expired && degree > keep;
    unsigned take = !refill ? 0 : degree-keep < n ? degree-keep : n;
    uint64_t now = mode == 3 ? 3 : 17+c+n;
    uint64_t transfer[8] = {count,8*stride,4,0,0,now,degree,10};
    uint64_t result[8] = {refill ? n : keep,8*stride,refill ? 0 : 4,refill ? 4 : 0,0,now,degree,10};
    uint64_t drbg[5], after[5], topic[57], final[57];
    memset(topic,0x97,sizeof topic);
    topic[0] = 1;
    topic[1] = mode == 5;
    topic[36] = mode == 6;
    topic[37] = 3;
    topic[38] = now-(expired ? 11 : 10);
    topic[39] = mode == 4 ? 0 : count;
    memcpy(final,topic,sizeof final);
    final[0] = mode != 4;
    final[37] = keep+take;
    for (unsigned i=0; i<32; ++i)
        ((uint8_t *)drbg)[i] = (uint8_t)(c + 13*i*i + 59*i);
    drbg[4] = UINT64_MAX-c;
    memcpy(after,drbg,sizeof after);
    if (refill && n) after[4] += n-1;

    memset(peers,0x35,sizeof peers);
    memset(column,0x58,sizeof column);
    memset(list,0xc7,sizeof list);
    for (unsigned i=0; i<count; ++i) {
        peers[23*i] = UINT64_C(1)<<32;
        peers[23*i+9] = 2;
        peers[23*i+10] = i == n+2 ? UINT64_MAX : 0;
        peers[23*i+20] = i == n+1 || (mode == 7 && i == n) ? UINT64_C(0xbff0000000000000)
            : i == n ? UINT64_C(0x7ff8000000000000) : UINT64_C(0x8000000000000000);
        column[stride*i] = (i >= n ? 5 : 1) | 8;
        column[stride*i+2] = 0;
    }
    memcpy(saved,peers,sizeof saved);
    memcpy(updated,column,sizeof updated);
    memcpy(want,list,sizeof want);
    for (unsigned i=n; i<count; ++i) updated[stride*i] &= ~UINT64_C(4);
    if (keep) {
        updated[stride*n] |= 4;
        want[2] = n;
    }
    if (refill) {
        for (unsigned j=0; j<n; ++j) want[2+j] = v->order[j];
        for (unsigned j=0; j<take; ++j) updated[stride*v->order[j]] |= 4;
    }
    if (test_fanout_maintain(peers,column,transfer,list+2,topic,drbg)) return 2;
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
        for (unsigned mode=0; mode<8; ++mode) {
            int rc = check(&cases[i],mode);
            if (rc) {
                fprintf(stderr,"fanout case %u mode %u failed at check %d\n",i,mode,rc);
                return rc;
            }
        }
    }
    puts("PASS FanoutMaintain 816 cases");
    return 0;
}
