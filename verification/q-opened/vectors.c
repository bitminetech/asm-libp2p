#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_q_opened(const uint64_t *, uint64_t *, uint64_t *);
enum { CONN=2048, STR=4096, MAP=5248, CMAP=5264, EVENTS=5280, HEAP=6144, SIZE=HEAP+65536 };
#define NIL UINT64_MAX
#define HI (UINT64_C(1)<<32)
static uint64_t before[SIZE/8+2], actual[SIZE/8+2];

static int check(unsigned local, unsigned mode, unsigned wireCase,
                 unsigned freeCase, unsigned room, unsigned notice) {
    uint64_t stream=wireCase==0?0:9*HI+wireCase-1;
    uint64_t handle=11*HI+(mode==1?1:0);
    uint64_t tag=local ? (mode==1?2*HI+3:mode==2?3*HI:2*HI) : 0;
    uint64_t a[7]={0xc0de,40,6,stream,handle,tag,0xdb01}, saved[7];
    uint64_t actions[14], expected[14];
    memcpy(saved,a,sizeof a);
    memset(expected,0xc8,sizeof expected);
    uint64_t *out=expected+1;
    out[0]=48+8*room;out[1]=32;out[2]=16;
    memcpy(actions,expected,sizeof actions);
    memset(before,0,sizeof before);
    before[0]=0xc1a0;before[SIZE/8+1]=0x1ace;
    uint64_t *state=before+1,*conn=state+CONN/8,*row=state+STR/8,*events=state+EVENTS/8;
    state[1296/8]=CONN;state[1304/8]=1;
    state[1312/8]=STR;state[1320/8]=3;
    state[1488/8]=MAP;state[1496/8]=CMAP;state[1504/8]=EVENTS;
    state[MAP/8]=state[MAP/8+1]=NIL;
    state[CMAP/8]=(!local && mode==2)?2:0;
    state[1464/8]=HEAP;state[1472/8]=SIZE-HEAP;
    for(unsigned i=0;i<48;++i)state[1592/8+i]=NIL;
    state[1592/8+16]=0;state[HEAP/8]=HI+16;state[HEAP/8+1]=state[HEAP/8+2]=NIL;
    conn[0]=7+HI*((!local && mode==3)?0:(!local && mode==6)?5:6);
    conn[1]=mode==4?0:1024;
    conn[2]=9;conn[1664/8]=(mode==5)?handle+HI:handle;
    conn[1520/8]=0;conn[1528/8]=freeCase==3?256:1;
    row[0]=(local && mode==6)?2:HI+2;
    row[2]=(local && mode==3)?17:0;
    row[3]=notice==0?1:notice==1?128:0;
    row[4]=notice==1?3:0;row[6]=0x40aa11;row[352/8]=3;
    row[11]=row[12]=row[14]=row[15]=NIL;
    row[46]=freeCase==0?7:HI+7;row[92]=freeCase==1?UINT32_MAX:HI+5;
    events[0]=40+8*room;events[1]=24;events[2]=16;
    for(unsigned j=5;j<13;++j)events[j]=0x908;
    memcpy(actual,before,sizeof actual);
    unsigned index=0;
    int bind=0,reject=0;
    if (mode!=0) reject=stream!=0;
    else if(local) {
        if(stream)bind=1;
        else {
            row[3]=(row[3]|32)&~UINT64_C(128);
            if(notice==0 && room>=4) {
                out[2]+=32;out[6]=32;out[7]=12;out[8]=row[6];out[9]=4;
            } else if(notice==1 && room>=3) {
                out[2]+=24;out[6]=24;out[7]=15;out[8]=tag;
            }
        }
    } else if(stream) {
        if(freeCase>=2)reject=1;
        else {
            index=1+freeCase;
            uint64_t *added=row+index*46;
            uint64_t next=HI+(uint32_t)(added[0]+1);
            memset(added,0,368);
            added[0]=next;added[7]=9;added[8]=added[9]=262144;
            added[11]=added[12]=added[15]=NIL;
            row[15]=index;
            conn[1520/8]=index;conn[1528/8]=2;
            bind=1;
        }
    }
    if(bind) {
        row[index*46+2]=stream;
        if((uint32_t)stream<3){
            uint32_t value=index;
            memcpy((unsigned char *)state+MAP+4*(uint32_t)stream,&value,sizeof value);
        }
    }
    if(reject && room>=4) {
        events[2]+=32;events[5]=32;events[6]=6;events[7]=stream;events[8]=0;
    }
    uint64_t status=test_q_opened(a+1,actual+1,actions+1);
    if(status || memcmp(actual,before,sizeof actual) || memcmp(a,saved,sizeof a) ||
       memcmp(actions,expected,sizeof actions)) {
        fprintf(stderr,"case %u %u %u %u %u %u status %llu\n",local,mode,wireCase,
                freeCase,room,notice,(unsigned long long)status);
        for(unsigned i=0;i<SIZE/8+2;i++)if(actual[i]!=before[i]){
            fprintf(stderr,"word %u got %llx expected %llx\n",i,(unsigned long long)actual[i],
                    (unsigned long long)before[i]);break;
        }
        return 1;
    }
    return 0;
}

int main(void){
    unsigned n=0;
    for(unsigned l=0;l<2;l++)
    for(unsigned m=0;m<7;m++)
    for(unsigned w=0;w<5;w++)
    for(unsigned f=0;f<4;f++)
    for(unsigned r=0;r<6;r++)
    for(unsigned a=0;a<3;a++){
        if(check(l,m,w,f,r,a))return 1;
        ++n;
    }
    printf("PASS %u q-opened cases\n",n);
    return 0;
}
