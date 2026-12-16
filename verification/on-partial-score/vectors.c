#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CALL __attribute__((sysv_abi))
#else
#define CALL
#endif

extern uint64_t CALL test_on_partial_score(uint64_t *state, const uint64_t *request);

enum { PEERS = 2048, TOPICS = 2432, MATRIX = 3808, BYTES = 4192 };

static uint64_t digest(const unsigned char *p, unsigned n) {
    uint64_t h = UINT64_C(14695981039346656037);
    while (n--) h = (h ^ *p++) * UINT64_C(1099511628211);
    return h;
}

static int check(unsigned slot, unsigned mode, unsigned hit, unsigned n,
                 unsigned verdict, unsigned member, unsigned capped) {
    uint64_t actual[BYTES/8+2], expected[BYTES/8+2], arg[38], copy[38];
    memset(actual,0,sizeof actual);
    memset(arg,0x67,sizeof arg);
    actual[0]=0x160f;
    actual[BYTES/8+1]=0x9862;
    uint64_t *s=actual+1, *q=arg+1;
    q[0]=n;
    unsigned char *name=(unsigned char *)(q+2);
    for(unsigned i=0;i<n;i++) name[i]=(unsigned char)(i*43);
    q[1]=digest(name,n);
    q[34]=(UINT64_C(0xffffffff)<<32) | (slot==4 ? UINT32_MAX : slot==3 ? 2 : 1);
    q[35]=verdict;
    s[920/8]=(mode!=0);
    s[1328/8]=PEERS;
    s[1336/8]=2;
    s[1344/8]=TOPICS;
    s[1352/8]=3;
    s[1360/8]=MATRIX;
    s[(PEERS+184)/8]=slot==1 ? UINT64_C(0x1fffffffe) :
        slot==2 ? UINT64_C(0x2ffffffff) : UINT64_C(0x1ffffffff);
    for (unsigned i=0; i<3; i++) {
        uint64_t *row=s+(TOPICS+i*456)/8;
        row[0]=i==1 ? 0 : 1;
        row[1]=mode==1 ? 1 : 2;
        row[2]=n;
        row[3]=q[1];
        memcpy(row+4,name,n);
        if (i!=hit && !(hit==0 && i==2)) {
            if(n) ((unsigned char *)(row+4))[n-1]^=1;
            else row[3]^=1;
        }
        row[368/8]=capped ? UINT64_C(0x3fe0000000000000) : UINT64_C(0x4000000000000000);
        row[400/8]=UINT64_C(0x4000000000000000);
        s[(MATRIX+(3+i)*64)/8]=member ? 3 : 1;
    }
    memcpy(copy,arg,sizeof arg);
    memcpy(expected,actual,sizeof actual);
    if(slot==0 && mode==2 && (hit==0 || hit==2)) {
        uint64_t *pt=expected+1+(MATRIX+(3+hit)*64)/8;
        if(verdict==1) {
            pt[3]=capped ? UINT64_C(0x3fe0000000000000) : UINT64_C(0x3ff0000000000000);
            if(member) pt[4]=UINT64_C(0x3ff0000000000000);
        } else pt[6]=UINT64_C(0x3ff0000000000000);
    }
    return test_on_partial_score(s,q)!=0 || memcmp(expected,actual,sizeof actual)
        || memcmp(arg,copy,sizeof arg);
}

int main(void) {
    unsigned cases=0;
    const unsigned lengths[]={0,1,7,256};
    for(unsigned slot=0;slot<5;slot++)
        for(unsigned mode=0;mode<3;mode++)
            for(unsigned hit=0;hit<4;hit++)
                for(unsigned j=0;j<4;j++)
                    for(unsigned verdict=1;verdict<=2;verdict++)
                        for(unsigned member=0;member<=1;member++)
                            for(unsigned capped=0;capped<=1;capped++) {
                                if(check(slot,mode,hit,lengths[j],verdict,member,capped)) {
                                    fprintf(stderr,"on-partial-score case %u failed\n",cases);
                                    return 1;
                                }
                                ++cases;
                            }
    printf("on-partial-score: %u cases passed\n",cases);
    return 0;
}
