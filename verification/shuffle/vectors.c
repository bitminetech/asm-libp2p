#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_shuffle(void *, const void *, void *);

struct sample { unsigned first, count, seed, order[16]; };
#define V(a,b,c,...) {a,b,c,{__VA_ARGS__}},
static const struct sample cases[] = {
#include "cases.inc"
};
#undef V

static uint32_t peers[65540] __attribute__((aligned(8)));
static uint32_t before[65540];
static unsigned char seen[65536];

static int run(unsigned first, unsigned n, unsigned c, const unsigned *order) {
    uint64_t arg[4] = {17, first, n, 13}, expected_arg[4];
    uint64_t drbg[7], after[7];
    for (unsigned i=0; i<sizeof drbg; ++i)
        ((unsigned char *)drbg)[i]=(unsigned char)(c+13*(i-8)*(i-8)+59*(i-8));
    drbg[5]=UINT64_MAX-c;
    memcpy(after,drbg,sizeof drbg);
    after[5]+= n ? n-1 : 0;
    memcpy(expected_arg,arg,sizeof arg);
    for (unsigned i=0; i<65540; ++i)
        before[i]=peers[i]=0x87650000u ^ (i-2-first);
    if (test_shuffle(peers+2,arg+1,drbg+1)) return 1;
    if (memcmp(drbg,after,sizeof drbg) || memcmp(arg,expected_arg,sizeof arg)) return 2;
    if (memcmp(peers,before,(first+2)*4) ||
        memcmp(peers+first+n+2,before+first+n+2,(65538-first-n)*4)) return 3;
    memset(seen,0,n);
    uint64_t sum=UINT64_C(14695981039346656037);
    for (unsigned i=0; i<n; ++i) {
        unsigned j=peers[first+i+2]^0x87650000u;
        if (j>=n || seen[j] || (order && order[i]!=j)) return 4;
        seen[j]=1;
        sum=(sum^j)*UINT64_C(1099511628211);
    }
    if (!order && sum!=UINT64_C(16699462782099541257)) return 5;
    return 0;
}

int main(void) {
    for (unsigned i=0; i<sizeof cases/sizeof cases[0]; ++i) {
        const struct sample *v=&cases[i];
        int rc=run(v->first,v->count,v->seed,v->order);
        if (rc) { fprintf(stderr,"shuffle %u failed (%d)\n",i,rc); return rc; }
    }
    int rc=run(0,65536,3,NULL);
    if (rc) return rc;
    puts("PASS shuffle 102 exact permutations and 65536-entry boundary");
    return 0;
}
