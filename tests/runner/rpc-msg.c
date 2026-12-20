#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif
extern uint64_t CORE test_rpc_msg( uint64_t *, const uint64_t *, uint64_t *, const uint64_t *);

enum { PEERS=2048, TOPICS=3072, SUBS=4096, INPUT=5120, PENDING=6144, HEAP=8192, N=73728, START=40 };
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
    state[1328/8]=PEERS;
    state[1344/8]=TOPICS;
    state[1352/8]=2;
    state[1360/8]=SUBS;
    peer[0]=UINT64_C(0xdeadbeef12345678);
    uint8_t *p=(uint8_t *)state+INPUT+shift;
    size_t pos=0;
    const unsigned lens[]={0,1,7,48,49,112,113,241};
    unsigned len=scenario==1 ? 0 : scenario==9 ? 49 : lens[shift];
    if (scenario==2) {field(p,&pos,2,17,0);field(p,&pos,4,5,255);}
    if (scenario==3) {field(p,&pos,7,3,31);p[pos++]=64;p[pos++]=1;}
    if (scenario>=4 && scenario<=7) {
        const unsigned signing[]={1,3,5,6};
        field(p,&pos,signing[scenario-4],3,42);
    }
    size_t data=scenario==1 ? 0 : field(p,&pos,2,len,77);
    size_t name=field(p,&pos,4,n,0);
    if (scenario==8) p[pos++]=0;
    if (scenario==10) {p[pos++]=18;p[pos++]=7;}
    if (scenario==11) field(p,&pos,4,0,0);
    uint64_t hash=UINT64_C(14695981039346656037);
    for (unsigned j=0;j<n;j++) hash=(hash^p[name+j])*UINT64_C(1099511628211);
    row[0]=1; row[1]=mode==3 ? 2 : mode==6 ? 1 : 3;
    row[2]=n>256 ? 256 : n;
    row[3]=hash+(mode==1);
    memcpy(row+4,p+name,row[2]);
    if (mode==2) row[4]^=1;
    state[920/8]=mode!=7;
    state[696/8]=scenario==9 ? 48 : 512;
    state[1424/8]=PENDING;
    state[1432/8]=2;
    state[PENDING/8]=UINT64_C(0x100000003);
    uint64_t *slot=state+(PENDING+96)/8;
    for (unsigned i=0;i<12;i++) slot[i]=UINT64_MAX;
    uint64_t gen=(shift==7 ? UINT64_C(0xffffffff) : 12);
    slot[0]=mode==4 ? UINT64_C(0x100000004) : gen;
    state[1464/8]=HEAP;
    state[1472/8]=65536;
    for (unsigned i=6;i<=16;i++) state[1592/8+i]=UINT64_MAX;
    if (mode!=5) state[1592/8+9]=0;
    state[HEAP/8]=UINT64_C(0x100000009);
    state[HEAP/8+1]=mode==8 ? 512 : UINT64_MAX;
    if (mode==8) state[(HEAP+512)/8]=UINT64_C(0x100000009);
    uint64_t req[3]={1,INPUT+shift,pos}, saved[3], now=47;
    uint64_t actions[64], expected[64], size=(n+63)&~UINT64_C(7);
    memset(actions,0xa5,sizeof actions);
    actions[0]=START+(room==0 ? 0 : room==1 ? size-1 : room==2 ? size : size+16);
    actions[1]=24; actions[2]=16;
    memcpy(saved,req,sizeof req);
    memcpy(before,state,sizeof state);
    memcpy(expected,actions,sizeof actions);
    unsigned active=scenario!=8 && scenario<10 && n>0 && n<=256 && (mode==0 || mode>=4);
    unsigned invalid=(scenario>=4 && scenario<=7) || scenario==9;
    unsigned give=active && !invalid && mode!=4;
    unsigned status=give && room<2;
    if (active && invalid && mode!=6 && mode!=7)
        before[(SUBS+3*64+48)/8]=UINT64_C(0x3ff0000000000000);
    if (give && !status && mode!=5) {
        unsigned order=6;
        while ((1u<<order)<len+16) order++;
        before[1592/8+9]=mode==8 ? 512 : UINT64_MAX;
        if (mode==8) before[(HEAP+512+16)/8]=UINT64_MAX;
        for (unsigned k=order;k<9;k++) {
            unsigned upper=1u<<k;
            before[1592/8+k]=upper;
            uint64_t *split=before+(HEAP+upper)/8;
            split[0]=UINT64_C(0x100000000)+k;
            split[1]=split[2]=UINT64_MAX;
        }
        before[HEAP/8]=order;
        before[1976/8]=1u<<order;
        memcpy((uint8_t *)before+HEAP+16,p+data,len);
        uint64_t *record=before+(PENDING+96)/8;
        memset(record,0,96);
        uint64_t next=(gen+1)&UINT64_C(0xffffffff);
        record[0]=UINT64_C(0x100000000)|next;
        record[1]=1;record[2]=1;record[3]=HEAP+16;record[4]=len;record[5]=47;
        uint64_t *a=expected+START/8;
        expected[2]+=size;
        memset(a,0,size);
        a[0]=size;a[1]=16;a[2]=(next<<32)|1;a[3]=UINT64_C(0x1234567800000001);
        a[4]=HEAP+16;a[5]=len;a[6]=n;
        memcpy(a+7,p+name,n);
    }
    uint64_t rc=test_rpc_msg(state,req,actions,&now);
    if (rc!=status || now!=47 || memcmp(req,saved,sizeof req) || memcmp(state,before,sizeof state) ||
        memcmp(actions,expected,sizeof actions)) {
        fprintf(stderr,"FAIL RpcMsg shift=%u length=%u case=%u mode=%u room=%u rc=%" PRIu64 "\n",
            shift,n,scenario,mode,room,rc);
        return 1;
    }
    return 0;
}

int main(void) {
    const unsigned lengths[]={0,1,7,8,9,127,128,255,256,257};
    unsigned count=0;
    for (unsigned shift=0;shift<8;shift++)
        for (unsigned i=0;i<sizeof lengths/sizeof lengths[0];i++)
            for (unsigned k=0;k<12;k++)
                for (unsigned m=0;m<9;m++)
                    for (unsigned r=0;r<4;r++) {
                        if (run(shift,lengths[i],k,m,r)) return 1;
                        count++;
                    }
    printf("PASS RpcMsg %u cases\n",count);
    return 0;
}
