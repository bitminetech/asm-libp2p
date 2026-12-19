#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif
extern uint64_t CORE test_conn_close(uint64_t *, const uint64_t *, uint64_t *, const uint64_t *);

#define NONE UINT64_MAX
#define USED (UINT64_C(1) << 32)
enum { CONN = 2048, STREAM = 6144, PEERS = 8192, TOPICS = 9216, CELLS = 10240,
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

/* Unbound inbound, unreported dial, already reported dial, secondary,
 * last connection, and takeover in either direction. */
static int run(unsigned mode, unsigned depth, unsigned quota, unsigned flags) {
    const unsigned limits[] = {0,23,24,31,32,56,79,80,112,192};
    uint64_t now = (flags & 1) ? NONE : 130;
    uint64_t q[2] = {UINT64_C(0x1234abcd) + flags,CONN};
    uint64_t a[40], w[40], saved[2], before = now;
    memcpy(saved,q,sizeof q);
    memset(a,0x5a,sizeof a);
    a[1]=24;
    a[2]=(flags&2) ? 8 : 0;
    a[0]=24+a[2]+limits[quota];
    memcpy(w,a,sizeof a);
    memset(state,0,sizeof state);
    uint64_t *c=state+CONN/8, *other=c+210, *peer=state+(PEERS+184)/8;
    state[0]=HEAP+CAP;
    state[920/8]=!!(flags&4);
    state[984/8]=100;
    state[1176/8]=1;
    state[1296/8]=CONN;
    state[1304/8]=2;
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
    unsigned phase = mode==7 ? 0 : mode==8 ? 7 : mode==9 ? UINT32_MAX : 1+quota%6;
    uint64_t generation = (flags&2) ? UINT32_MAX : 9;
    c[0]=phase*USED+generation;
    c[1]=mode==1 ? 1 : mode==2 ? 257 : 0;
    if (flags&1) c[1]|=1024;
    if (flags&4) c[1]|=512;
    c[2]=mode<3 ? NONE : 1;
    c[3]=UINT64_C(0x76543210abcdefab);
    c[16]=(flags&8) ? HEAP+16 : 0;
    c[17]=91;
    c[19]=143;
    c[203]=17;
    c[190]=depth ? 0 : NONE;
    c[191]=depth;
    c[193]=c[183]=depth ? depth-1 : NONE;
    other[0]=(mode==3 || mode>=5 ? 6 : 4)*USED+1;
    other[1]=1024+(mode==6);
    other[2]=1;
    other[4]=6;
    other[6]=123;
    other[7]=456;
    other[190]=NONE;
    peer[0]=USED+27;
    peer[1]=mode==3;
    peer[2]=4;
    peer[3]=UINT64_C(0x0123456789abcdef);
    peer[9]=23;
    peer[10]=peer[11]=NONE;
    peer[21]=peer[22]=5;
    memset(state+RINGS/8,0xbc,96);
    for (unsigned j=0;j<4;++j) {
        uint64_t *r=state+(STREAM+368*j)/8;
        r[0]=USED+17+j;
        r[3]=j==1 ? 1 : 128;
        r[4]=j==1 ? 0 : 3;
        r[6]=33+j;
        r[7]=NONE;
        r[11]=r[12]=NONE;
        r[14]=j+1<depth ? j+1 : NONE;
        r[15]=j ? j-1 : NONE;
        r[44]=3;
    }
    memcpy(expected,state,sizeof state);
    if (phase>=1 && phase<=6) {
        uint64_t *d=expected+CONN/8, *p=expected+(PEERS+184)/8;
        for (unsigned j=0;j<depth;++j) {
            uint64_t *r=expected+(STREAM+368*j)/8;
            uint64_t *out=append(w,j==1 ? 32 : 24,j==1 ? 12 : 15);
            if (out && j==1) { out[2]=r[6]; out[3]=7; }
            else if (out) out[2]=(r[0]<<32)|j;
            r[0]-=USED;
            if (j+1<depth) r[46+15]=NONE;
        }
        d[190]=d[193]=d[183]=NONE;
        d[191]=0;
        d[2]=NONE;
        if (mode==1) {
            d[1]|=256;
            uint64_t *out=append(w,32,9);
            if (out) { out[2]=d[3]; out[3]=q[0]; }
        } else if (mode==4) {
            uint64_t *out=append(w,80,8);
            if (out) { out[2]=27*USED+1; out[3]=4; out[4]=UINT64_C(0x89abcdef); }
            for (unsigned j=0;j<1024;++j) expected[PROMISE/8+7*j]=NONE;
            p[1]=NONE;
            if (flags&4) { p[0]=2*USED+28; p[19]=now+100; }
            else p[0]=27;
        } else if (mode>=5) {
            p[1]=1;
            p[9]=22+(mode==6);
            p[12]=123;
            p[13]=456;
            p[14]=6;
            p[21]=p[22]=0;
            memset(expected+(RINGS+48)/8,0,48);
        }
        if (flags&8) {
            expected[HEAP/8]=USED+6;
            expected[HEAP/8+1]=expected[HEAP/8+2]=NONE;
            expected[1592/8+6]=0;
            expected[1976/8]-=64;
        }
        d[16]=d[17]=d[19]=d[203]=0;
        d[0]=7*USED+generation;
        uint64_t *close=(d[1]&1024) ? NULL : append(w,24,5);
        if (close) { close[2]=generation*USED; d[1]&=~UINT64_C(512); }
        else d[1]|=512;
    }
    uint64_t status=test_conn_close(state,q,a,&now);
    if (status || before!=now || memcmp(saved,q,sizeof saved) || memcmp(a,w,sizeof a) ||
        memcmp(state,expected,sizeof state)) {
        fprintf(stderr,"mode %u depth %u quota %u flags %u status %" PRIu64 "\n",mode,depth,quota,flags,status);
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
    for (unsigned d=0;d<(m<5 ? 5u : 1u);++d)
    for (unsigned i=0;i<10;++i)
    for (unsigned f=0;f<16;++f) {
        if (run(m,d,i,f)) return 1;
        ++n;
    }
    printf("PASS ConnClose %u cases\n",n);
    return 0;
}
