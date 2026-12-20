#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif
extern uint64_t CORE test_rpc_sub( uint64_t *, const uint64_t *, uint64_t *, const uint64_t *);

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
    state[1328/8]=PEERS;
    state[1344/8]=TOPICS;
    state[1352/8]=2;
    state[1360/8]=SUBS;
    peer[0]=UINT64_C(0xdeadbeef12345678);
    uint8_t *p=(uint8_t *)state+INPUT+shift;
    size_t pos=0;
    unsigned subscribe=(scenario%2==0);
    if (scenario==2 || scenario==3) {
        p[pos++]=8; p[pos++]=!subscribe;
        field(p,&pos,2,7,193);
    }
    if (scenario==4 || scenario==5) {
        field(p,&pos,1,3,29);
        p[pos++]=16; p[pos++]=2;
        p[pos++]=53; pos+=4;
        p[pos++]=57; pos+=8;
    }
    if (scenario!=1) {p[pos++]=8;p[pos++]=subscribe ? 7 : 0;}
    size_t name=field(p,&pos,2,n,0);
    p[pos++]=32; p[pos++]=shift%2;
    p[pos++]=24; p[pos++]=(shift>>1)%2;
    p[pos++]=32; p[pos++]=0;
    if (scenario==6) p[pos++]=0;
    if (scenario==7) {p[pos++]=18; p[pos++]=5;}
    if (scenario==8) p[pos++]=128;
    if (scenario==9) p[pos++]=11;
    if (scenario==10) field(p,&pos,2,0,0);
    if (scenario==11) {p[pos++]=8; p[pos++]=128;}
    uint64_t hash=UINT64_C(14695981039346656037);
    for (unsigned j=0;j<n;j++) hash=(hash^p[name+j])*UINT64_C(1099511628211);
    uint64_t flags=(shift&2) ? 24 : (shift&1) ? 16 : 0;
    uint64_t old=mode>=1 && mode<=4 ? (57+2*(mode-1)) : 0;
    state[(SUBS+3*64)/8]=old;
    state[TOPICS/8]=mode==6;
    row[0]=1;
    row[1]=mode==4;
    row[2]=n>256 ? 256 : n;
    row[3]=hash+(mode==5 || mode==6);
    memcpy(row+4,p+name,row[2]);
    if (mode==7) row[4]^=1;
    row[36]=(old>>1)&1;
    row[37]=(old>>2)&1;
    row[39]=(old&1)+(mode==3);
    uint64_t req[3]={1,INPUT+shift,pos}, saved[3], now=47;
    uint64_t actions[64], expected[64], size=(n+47)&~UINT64_C(7);
    memset(actions,0xa5,sizeof actions);
    actions[0]=START+(room==0 ? 0 : room==1 ? size-1 : room==2 ? size : size+16);
    actions[1]=24; actions[2]=16;
    memcpy(saved,req,sizeof req);
    memcpy(before,state,sizeof state);
    memcpy(expected,actions,sizeof actions);
    unsigned create=mode>=5;
    unsigned active=scenario<6 && n>0 && n<=256 && (!create || (subscribe && mode!=6));
    unsigned give=active && (old&1)!=subscribe;
    unsigned status=give && room<2;
    uint64_t *out=before+(TOPICS+(create ? 0 : 456))/8;
    uint64_t *cell=before+(SUBS+(create ? 2 : 3)*64)/8;
    if (give && !status) {
        uint64_t *a=expected+START/8;
        expected[2]+=size;
        memset(a,0,size);
        a[0]=size; a[1]=19; a[2]=UINT64_C(0x1234567800000001); a[3]=subscribe; a[4]=n;
        memcpy(a+5,p+name,n);
        if (create) {
            out[0]=1;out[2]=n;out[3]=hash;
            memcpy(out+4,p+name,n);
        }
        if (subscribe) out[39]++;
        else {
            out[36]=out[37]=0;
            out[39]--;
            *cell=old&~UINT64_C(31);
            if (!out[1] && !out[39]) out[0]=0;
        }
    }
    if (active && subscribe && !status) *cell=(old&~UINT64_C(24))|flags|1;
    uint64_t rc=test_rpc_sub(state,req,actions,&now);
    if (rc!=status || now!=47 || memcmp(req,saved,sizeof req) || memcmp(state,before,sizeof state) ||
        memcmp(actions,expected,sizeof actions)) {
        fprintf(stderr,"FAIL RpcSub shift=%u length=%u case=%u mode=%u room=%u rc=%" PRIu64 "\n",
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
                for (unsigned m=0;m<8;m++)
                    for (unsigned r=0;r<4;r++) {
                        if (run(shift,lengths[i],k,m,r)) return 1;
                        count++;
                    }
    printf("PASS RpcSub %u cases\n",count);
    return 0;
}
