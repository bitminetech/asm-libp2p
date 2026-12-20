#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif
extern uint64_t CORE test_rpc_partial(const uint64_t *, const uint64_t *, uint64_t *, uint64_t *);

enum { PEERS=2048, TOPICS=3072, SUBS=4096, INPUT=5120, N=6144, START=40 };
static uint64_t state[N/8], before[N/8];

static size_t field(uint8_t *p, size_t *pos, unsigned number, unsigned n, uint8_t seed) {
    p[(*pos)++]=(uint8_t)(number*8+2);
    if (n>=128) p[(*pos)++]=(uint8_t)((n&127)|128);
    p[(*pos)++]=(uint8_t)(n>=128 ? n/128 : n);
    size_t start=*pos;
    for (unsigned k=0;k<n;k++) p[(*pos)++]=(uint8_t)(seed+k*29);
    return start;
}

static int run(unsigned shift, unsigned n, unsigned scenario, unsigned mode, unsigned room) {
    memset(state,0,sizeof state);
    uint64_t *peer=state+(PEERS+184)/8, *row=state+(TOPICS+456)/8;
    state[1216/8]=scenario!=1;
    state[1328/8]=PEERS;
    state[1336/8]=2;
    state[1344/8]=TOPICS;
    state[1352/8]=2;
    state[1360/8]=SUBS;
    peer[0]=UINT64_C(0xdeadbeef12345678);
    peer[9]=scenario==2 ? 63 : 127;
    uint64_t flags=shift%4;
    state[(SUBS+3*64)/8]=7+(flags<<3);
    uint8_t *p=(uint8_t *)state+INPUT+shift;
    size_t pos=0;
    if (scenario==3) {
        field(p,&pos,1,9,34);
        field(p,&pos,2,2,25);
        field(p,&pos,3,4,7);
        field(p,&pos,4,3,19);
    }
    if (scenario==4) {
        p[pos++]=8; p[pos++]=128; p[pos++]=1;
        field(p,&pos,5,7,1);
        p[pos++]=13; pos+=4;
        p[pos++]=17; pos+=8;
    }
    unsigned groupLen=scenario==5 ? 0 : 3;
    size_t group=scenario==6 ? 0 : field(p,&pos,2,groupLen,21);
    size_t name=scenario==7 ? 0 : field(p,&pos,1,n,0);
    unsigned messageLen=scenario==8 || scenario==10 ? 0 : 5;
    unsigned metaLen=scenario==9 || scenario==10 ? 0 : 2;
    size_t msg=field(p,&pos,3,messageLen,32);
    size_t meta=field(p,&pos,4,metaLen,64);
    if (scenario==11) p[pos++]=0;
    if (scenario==12) { p[pos++]=10; p[pos++]=6; }
    if (scenario==13) p[pos++]=0x80;
    if (scenario==14) p[pos++]=0x0b;
    if (scenario==15) {msg=field(p,&pos,3,0,2);messageLen=0;}
    uint64_t hash=UINT64_C(14695981039346656037);
    for (unsigned j=0;j<n;j++) hash=(hash^p[name+j])*UINT64_C(1099511628211);
    row[0]=1;
    row[1]=mode==1 ? 0 : 4;
    row[2]=n>256 ? 0 : n;
    row[3]=hash+(mode==2);
    if (n<=256) memcpy(row+4,p+name,n);
    if (mode==3) row[4]^=1;
    if (mode!=0) messageLen=0;
    uint64_t req[3]={1,INPUT+shift,pos}, saved[3], kept=UINT64_MAX;
    uint64_t actions[64], expected[64], size=(n+95)&~UINT64_C(7);
    memset(actions,0xa5,sizeof actions);
    actions[0]=START+(room==0 ? 0 : room==1 ? size-1 : room==2 ? size : size+16);
    actions[1]=24; actions[2]=16;
    memcpy(saved,req,sizeof req);
    memcpy(before,state,sizeof state);
    memcpy(expected,actions,sizeof actions);
    unsigned give=scenario!=1 && scenario!=2 && scenario!=6 && scenario!=7 &&
        (scenario<11 || scenario==15) && n>0 && n<=256 && (messageLen || metaLen);
    unsigned status=give && room<2;
    if (give && !status) {
        uint64_t *a=expected+START/8;
        expected[2]+=size;
        memset(a,0,size);
        a[0]=size; a[1]=20; a[2]=UINT64_C(0x1234567800000001);
        a[3]=mode<2 ? flags : 0; a[4]=n; a[5]=req[1]+group; a[6]=groupLen;
        a[7]=metaLen ? req[1]+meta : 0; a[8]=metaLen;
        a[9]=messageLen ? req[1]+msg : 0; a[10]=messageLen;
        memcpy(a+11,p+name,n);
    }
    uint64_t rc=test_rpc_partial(state,req,actions,&kept);
    if (rc!=status || kept!=(status ? UINT64_MAX : give) ||
        memcmp(req,saved,sizeof req) || memcmp(state,before,sizeof state) ||
        memcmp(actions,expected,sizeof actions)) {
        fprintf(stderr,"FAIL RpcPartial shift=%u length=%u case=%u mode=%u room=%u rc=%" PRIu64 " kept=%" PRIu64 "\n",
            shift,n,scenario,mode,room,rc,kept);
        return 1;
    }
    return 0;
}

int main(void) {
    const unsigned lengths[]={0,1,7,8,9,127,128,255,256,257};
    unsigned count=0;
    for (unsigned shift=0;shift<8;shift++)
        for (unsigned i=0;i<sizeof lengths/sizeof lengths[0];i++)
            for (unsigned k=0;k<16;k++)
                for (unsigned m=0;m<4;m++)
                    for (unsigned r=0;r<4;r++) {
                        if (run(shift,lengths[i],k,m,r)) return 1;
                        count++;
                    }
    printf("PASS RpcPartial %u cases\n",count);
    return 0;
}
