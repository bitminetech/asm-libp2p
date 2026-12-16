#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_yamux_stream(uint64_t *, const uint64_t *, uint64_t *);

enum { ROW = 368, TABLE = 7168, WORDS = (TABLE + 257*ROW)/8 + 2 };
static uint64_t actual[WORDS], expected[WORDS];

static int check(unsigned mode, unsigned side, uint64_t id, unsigned dial, unsigned backlog, unsigned resets) {
    const uint64_t nil = UINT64_MAX, phase = UINT64_C(1)<<32;
    const uint64_t conn = 2048 + 1680*dial;
    const unsigned n = mode == 6 ? 257 : 4;
    const unsigned count = mode == 6 ? 256 : mode == 5 ? 4 : mode == 0 ? 0 : 2;
    const uint64_t head = count ? 0 : nil;
    const uint64_t peer = 0x98;
    uint64_t req[] = {0xa711,conn,id,side,0x701}, out[] = {0xb123,0xcd11,0x456};
    memset(expected,0x9d,sizeof expected);
    uint64_t *state = expected+1, *c = state+conn/8;
    state[1296/8]=2048;
    state[1304/8]=3;
    state[1312/8]=TABLE;
    state[1320/8]=n;
    c[1]=dial+128;
    c[2]=peer;
    c[1520/8]=head;
    c[1528/8]=count;
    c[1536/8]=backlog;
    c[1632/8]=resets;
    for (unsigned i=0;i<n;++i) {
        uint64_t *row=state+(TABLE+i*ROW)/8;
        row[0]=UINT32_MAX;
        if (i>=count) continue;
        row[0]+=3*phase;
        row[1]=dial;
        row[2]=((i==0 && (mode==2 || mode==3)) || (i==1 && (mode==1 || mode==3))) ? id : 22+i;
        row[3]=8+(i&1);
        row[14]=i+1<count ? i+1 : nil;
        row[15]=i ? i-1 : nil;
    }
    memcpy(actual,expected,sizeof actual);
    uint64_t want=0;
    if (side) {
        if (mode==1 || mode==3) want=TABLE+ROW;
        else if (mode==2) want=TABLE;
    } else if ((id&1)==dial || mode==2 || mode==3) {
        want=nil;
    } else if (backlog==256 || mode==5 || mode==6) {
        if (resets<6) {
            uint32_t wire=(uint32_t)id;
            memcpy((uint8_t *)c+1640+4*resets,&wire,4);
            c[1632/8]=resets+1;
        }
    } else {
        want=TABLE+count*ROW;
        uint64_t *row=state+want/8;
        memset(row,0,ROW);
        row[0]=phase;
        row[1]=dial;
        row[2]=id;
        row[3]=4;
        row[7]=peer;
        row[8]=row[9]=262144;
        row[11]=row[12]=row[15]=nil;
        row[14]=head;
        c[1520/8]=count;
        c[1528/8]=count+1;
        c[1536/8]=backlog+1;
        if (count) state[TABLE/8+15]=count;
    }
    return test_yamux_stream(actual+1,req+1,out+1)!=0 || out[1]!=want ||
        out[0]!=0xb123 || out[2]!=0x456 || req[0]!=0xa711 || req[1]!=conn ||
        req[2]!=id || req[3]!=side || req[4]!=0x701 || memcmp(actual,expected,sizeof actual);
}

int main(void) {
    const uint64_t ids[] = {1,2,UINT32_MAX};
    const unsigned depth[] = {0,255,256}, queued[] = {0,5,6};
    unsigned cases=0;
    for (unsigned m=0;m<7;++m)
        for (unsigned s=0;s<2;++s)
            for (unsigned i=0;i<3;++i)
                for (unsigned dial=0;dial<2;++dial)
                    for (unsigned b=0;b<3;++b)
                        for (unsigned r=0;r<3;++r) {
                            if (check(m,s,ids[i],dial,depth[b],queued[r])) {
                                fprintf(stderr,"yamux-stream mismatch %u %u %u %u %u %u\n",m,s,i,dial,b,r);
                                return 1;
                            }
                            ++cases;
                        }
    printf("yamux-stream: %u cases passed\n",cases);
    return 0;
}
