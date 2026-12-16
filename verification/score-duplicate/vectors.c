#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CALL __attribute__((sysv_abi))
#else
#define CALL
#endif

extern uint64_t CALL test_score_duplicate(uint64_t *state, const uint64_t *request);

enum { TOPICS = 49520, MATRIX = 50432, SEEN = 83456, BYTES = SEEN + 96 };

static int check(unsigned status, unsigned n, unsigned hit, unsigned mode, unsigned mesh,
                 unsigned timing, unsigned capped) {
    static uint64_t actual[BYTES/8+2], expected[BYTES/8+2];
    uint64_t input[7] = {0xabcd,257,n,!status && hit && n,SEEN,0,0xcafe}, copy[7];
    memset(actual,0,sizeof actual);
    actual[0]=0x160f;
    actual[BYTES/8+1]=0x9862;
    uint64_t *s=actual+1, *row=s+(TOPICS+456)/8, *seen=s+SEEN/8;
    const uint64_t now[] = {109,110,111,2,99};
    input[5]=now[timing];
    s[920/8]=mode!=0;
    s[1328/8]=2048;
    s[1336/8]=258;
    s[1344/8]=TOPICS;
    s[1352/8]=2;
    s[1360/8]=MATRIX;
    row[0]=mode!=1;
    row[1]=mode==2 ? 1 : 2;
    row[368/8]=UINT64_C(0x4000000000000000);
    row[400/8]=capped ? UINT64_C(0x3fe0000000000000) : UINT64_C(0x4000000000000000);
    row[416/8]=10;
    seen[6]=status;
    seen[7]=timing==3 ? UINT64_MAX-7 : 100;
    seen[8]=1+((uint64_t)n<<32);
    for(unsigned i=0;i<n;i++) {
        uint16_t peer=hit && i+1==n ? 257 : i;
        memcpy((unsigned char *)seen+72+2*i,&peer,2);
    }
    const unsigned cell=(MATRIX+(257*2+1)*64)/8;
    s[cell]=mesh ? 3 : 1;
    memcpy(copy,input,sizeof copy);
    memcpy(expected,actual,sizeof actual);
    uint64_t *pt=expected+1+cell;
    if(!status && n<12 && (!hit || !n)) {
        uint64_t *dst=expected+1+SEEN/8;
        uint16_t peer=257;
        memcpy((unsigned char *)dst+72+2*n,&peer,2);
        dst[8]=1+((uint64_t)(n+1)<<32);
    } else if(mode==3 && status==1 && mesh && (timing<2 || timing==3)) {
        pt[4]=capped ? UINT64_C(0x3fe0000000000000) : UINT64_C(0x3ff0000000000000);
    } else if(mode==3 && status==2) pt[6]=UINT64_C(0x3ff0000000000000);
    return test_score_duplicate(s,input+1)!=0 || memcmp(expected,actual,sizeof actual)
        || memcmp(input,copy,sizeof copy);
}

int main(void) {
    unsigned cases=0;
    for(unsigned status=0;status<4;status++)
    for(unsigned n=0;n<=12;n++)
    for(unsigned hit=0;hit<2;hit++)
    for(unsigned mode=0;mode<4;mode++)
    for(unsigned mesh=0;mesh<2;mesh++)
    for(unsigned timing=0;timing<5;timing++)
    for(unsigned capped=0;capped<2;capped++) {
        if(check(status,n,hit,mode,mesh,timing,capped)) {
            fprintf(stderr,"score-duplicate case %u failed\n",cases);
            return 1;
        }
        ++cases;
    }
    printf("score-duplicate: %u cases passed\n",cases);
    return 0;
}
