#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_stream_new(uint64_t *, const uint64_t *, uint64_t *);

enum { ROW = 368, TABLE = 7168, WORDS = (TABLE + 260*ROW)/8 + 2 };
static uint64_t actual[WORDS], expected[WORDS];

static int check(unsigned vacancy, unsigned mode, unsigned seed, unsigned owner, uint64_t local) {
    const uint64_t nil = UINT64_MAX, phase = UINT64_C(1)<<32;
    const uint64_t conn = 2048 + owner*1680;
    const uint64_t count = mode == 0 ? 0 : mode == 1 ? 1 : mode == 2 ? 255 : 256;
    const uint64_t n = vacancy == 4 && count == 0 ? 0 : count+4;
    const uint64_t empty = vacancy < 3 ? (vacancy == 0 ? 0 : vacancy == 1 ? n/2 : n-1) : (vacancy == 4 && n ? 1 : n);
    const uint64_t head = count == 0 ? nil : (empty == 0 ? 1 : 0);
    const uint64_t gen = seed == 2 ? UINT32_MAX : seed*111;
    const uint64_t id = seed == 2 ? nil : seed*123;
    const uint64_t peer = owner == 2 ? nil : 37*owner;
    uint64_t req[] = {0xa711,conn,id,local,0x701}, out[] = {0xb123,0xcd11,0x456};
    memset(expected,0x9d,sizeof expected);
    uint64_t *state = expected+1;
    state[1296/8]=2048;
    state[1304/8]=3;
    state[1312/8]=TABLE;
    state[1320/8]=n;
    state[(conn+16)/8]=peer;
    state[(conn+1520)/8]=head;
    state[(conn+1528)/8]=count;
    for (unsigned i=0;i<n;++i)
        state[(TABLE+i*ROW)/8]=gen+(i == empty || (vacancy == 4 && i+1 == n) ? 0 : 3*phase);
    memcpy(actual,expected,sizeof actual);
    uint64_t want=0;
    if (count < 256 && empty < n) {
        want=TABLE+empty*ROW;
        uint64_t *row=state+want/8;
        memset(row,0,ROW);
        row[0]=phase+(uint32_t)(gen+1);
        row[1]=owner;
        row[2]=id;
        row[3]=local;
        row[7]=peer;
        row[8]=row[9]=262144;
        row[11]=row[12]=row[15]=nil;
        row[14]=head;
        state[(conn+1520)/8]=empty;
        state[(conn+1528)/8]=count+1;
        if (head != nil) state[(TABLE+head*ROW+120)/8]=empty;
    }
    return test_stream_new(actual+1,req+1,out+1)!=0 || out[1]!=want ||
        out[0]!=0xb123 || out[2]!=0x456 || req[0]!=0xa711 || req[1]!=conn ||
        req[2]!=id || req[3]!=local || req[4]!=0x701 || memcmp(actual,expected,sizeof actual);
}

int main(void) {
    unsigned cases=0;
    for (unsigned v=0;v<5;++v)
        for (unsigned m=0;m<4;++m)
            for (unsigned s=0;s<3;++s)
                for (unsigned owner=0;owner<3;++owner)
                    for (unsigned local=0;local<2;++local) {
                        if (check(v,m,s,owner,local)) {
                            fprintf(stderr,"stream-new mismatch %u %u %u %u %u\n",v,m,s,owner,local);
                            return 1;
                        }
                        ++cases;
                    }
    printf("stream-new: %u cases passed\n",cases);
    return 0;
}
