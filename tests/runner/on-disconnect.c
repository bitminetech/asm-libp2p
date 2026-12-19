#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif
extern uint64_t CORE test_on_disconnect(uint64_t *, const uint64_t *, uint64_t *, const uint64_t *);

#define NONE UINT64_MAX
#define USED (UINT64_C(1) << 32)
enum { CONN = 2048, STREAM = 7168, PEERS = 8192, TOPICS = 9216, CELLS = 10240,
       RINGS = 11264, PROMISE = 12288, HEAP = 73728, CAP = 65536, WORDS = (HEAP+CAP)/8+2 };
static uint64_t state[WORDS], expected[WORDS];

static uint64_t *append(uint64_t *a, unsigned size, unsigned kind) {
    if (size > a[0]-a[1]-a[2]) return NULL;
    uint64_t *p = a+(a[1]+a[2])/8;
    a[2] += size;
    memset(p,0,size);
    p[0]=size;
    p[1]=kind;
    return p;
}

/* Pinned peer and connection layout. The last three modes use stale,
 * out-of-range and retained handles. Check every state and action byte. */
static int run(unsigned mode, unsigned primary, unsigned quota, unsigned flags) {
    const unsigned limits[] = {0,23,24,31,32,56,79,80,112,192};
    uint64_t now = (flags & 1) ? NONE : 130;
    uint64_t handle = (mode==7 ? 26 : 27)*USED + (mode==8 ? 2 : 1);
    uint64_t q[2] = {handle,0xaaaa}, a[40], w[40], saved[2], before = now;
    memcpy(saved,q,sizeof q);
    memset(a,0x5a,sizeof a);
    a[1]=24;
    a[2]=(flags&2) ? 8 : 0;
    a[0]=24+a[2]+limits[quota];
    memcpy(w,a,sizeof a);
    memset(state,0,sizeof state);
    uint64_t *peer=state+(PEERS+184)/8;
    state[0]=HEAP+CAP;
    state[920/8]=!!(flags&4);
    state[984/8]=100;
    state[1176/8]=1;
    state[1296/8]=CONN;
    state[1304/8]=3;
    state[1312/8]=STREAM;
    state[1320/8]=4;
    state[1328/8]=PEERS;
    state[1336/8]=2;
    state[1344/8]=TOPICS;
    state[1352/8]=1;
    state[1360/8]=CELLS;
    state[1440/8]=PROMISE;
    state[1464/8]=HEAP;
    state[1472/8]=CAP;
    state[1480/8]=RINGS;
    state[1976/8]=CAP;
    for (unsigned j=0;j<48;++j) state[1592/8+j]=NONE;
    for (unsigned j=0;j<CAP;j+=64) state[(HEAP+j)/8]=6;
    for (unsigned j=0;j<1024;++j) state[PROMISE/8+7*j]=j%3 ? NONE : 1;
    peer[0]=(mode==9 ? 2 : 1)*USED+27;
    peer[1]=primary;
    peer[2]=4;
    peer[3]=UINT64_C(0x0123456789abcdef);
    peer[9]=23;
    peer[10]=peer[11]=NONE;
    peer[21]=peer[22]=5;
    for (unsigned i=0;i<3;++i) {
        uint64_t *c=state+CONN/8+210*i;
        unsigned phase=(i==primary || mode==0 || mode>=4 || (mode==1 && i<primary) ||
                        (mode==2 && i>primary)) ? 6 : 4;
        c[0]=phase*USED+9+i;
        c[1]=((flags&1) && i!=1 ? 1024 : 0) | (flags&8 ? 512 : 0);
        c[2]=(i!=primary && (mode==4 || (mode==5 && i==1))) ? 0 : 1;
        if (mode==6 && i!=primary) c[2]=NONE;
        c[17]=91+i;
        c[19]=143;
        c[203]=17;
        c[190]=c[193]=c[183]=NONE;
    }
    memcpy(expected,state,sizeof state);
    if (mode<7) {
        for (unsigned j=0;j<=3;++j) {
            unsigned i = j==3 ? primary : j;
            uint64_t *d=expected+CONN/8+210*i, *p=expected+(PEERS+184)/8;
            if (j!=3 && (i==primary || d[0]/USED!=6 || d[2]!=1)) continue;
            d[2]=NONE;
            if (j==3) {
                uint64_t *out=append(w,80,8);
                if (out) { out[2]=27*USED+1; out[3]=4; out[4]=UINT64_C(0x89abcdef); }
                for (unsigned k=0;k<1024;++k) expected[PROMISE/8+7*k]=NONE;
                p[1]=NONE;
                if (flags&4) { p[0]=2*USED+28; p[19]=now+100; }
                else p[0]=27;
            }
            d[17]=d[19]=d[203]=0;
            d[0]=7*USED+9+i;
            uint64_t *close=(d[1]&1024) ? NULL : append(w,24,5);
            if (close) { close[2]=(9+i)*USED+i; d[1]&=~UINT64_C(512); }
            else d[1]|=512;
        }
    }
    uint64_t status=test_on_disconnect(state,q,a,&now);
    if (status || before!=now || memcmp(saved,q,sizeof saved) || memcmp(a,w,sizeof a) ||
        memcmp(state,expected,sizeof state)) {
        fprintf(stderr,"mode %u primary %u quota %u flags %u status %" PRIu64 "\n",mode,primary,quota,flags,status);
        for (unsigned i=0;i<WORDS;++i) if (state[i]!=expected[i]) {
            fprintf(stderr,"state+%u got %" PRIx64 " expected %" PRIx64 "\n",8*i,state[i],expected[i]);
            break;
        }
        for (unsigned i=0;i<40;++i) if (a[i]!=w[i]) {
            fprintf(stderr,"actions+%u got %" PRIx64 " expected %" PRIx64 "\n",8*i,a[i],w[i]);
            break;
        }
        return 1;
    }
    return 0;
}

int main(void) {
    unsigned n=0;
    for (unsigned m=0;m<10;++m)
    for (unsigned d=0;d<3;++d)
    for (unsigned i=0;i<10;++i)
    for (unsigned f=0;f<16;++f) {
        if (run(m,d,i,f)) return 1;
        ++n;
    }
    printf("PASS OnDisconnect %u cases\n",n);
    return 0;
}
