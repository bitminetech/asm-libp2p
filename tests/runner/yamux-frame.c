#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif
extern uint64_t CORE test_yamux_frame(uint64_t *, const uint64_t *, uint64_t *, const uint64_t *);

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
    uint64_t q[1] = {CONN};
    uint64_t a[40], w[40], saved[1], before = now;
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
    c[179]=flags%4==0 ? 255 : flags%4==1 ? 0xff00 : flags%4==2 ? 0 : 0x300;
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
            if (out) { out[2]=d[3]; out[3]=7; }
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
    uint64_t status=test_yamux_frame(state,q,a,&now);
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


static void header(uint64_t *c, unsigned type, unsigned flags, uint32_t id, uint32_t size) {
    c[179]=((uint64_t)__builtin_bswap32(id)<<32) | ((uint64_t)__builtin_bswap16(flags)<<16) | (type<<8);
    c[180]=UINT64_C(0xfdecab1200000000) | __builtin_bswap32(size);
}

static int ping(unsigned count, unsigned syn, uint32_t size) {
    uint64_t req=CONN, now=123, actions[3]={24,24,0};
    memset(state,0x5a,sizeof state);
    uint64_t *c=state+CONN/8;
    c[187]=count;
    header(c,2,0x8000|syn,0,size);
    memcpy(expected,state,sizeof state);
    if (syn && count<4) {
        unsigned shift = 32*(count%2);
        uint64_t *d=expected+CONN/8;
        d[187]++;
        d[188+count/2]=(d[188+count/2]&~(UINT64_C(0xffffffff)<<shift))|((uint64_t)size<<shift);
    }
    return test_yamux_frame(state,&req,actions,&now) || now!=123 || req!=CONN ||
        actions[0]!=24 || actions[1]!=24 || actions[2]!=0 || memcmp(expected,state,sizeof state);
}

/* NewStream with a name, wraparound generation, full table and reset queue. */
static int create(unsigned vacancy, unsigned count, uint64_t id) {
    uint64_t req[1] = {CONN}, before[1], now=91;
    uint64_t actions[3] = {24,24,0};
    memcpy(before,req,sizeof req);
    memset(state,0,sizeof state);
    state[1296/8]=CONN;
    state[1304/8]=2;
    state[1312/8]=STREAM;
    state[1320/8]=4;
    uint64_t *c=state+CONN/8;
    header(c,0,1,id,262144);
    c[2]=NONE;
    c[190]=NONE;
    c[204]=count;
    for (unsigned j=0;j<4;++j) state[(STREAM+j*368)/8]=UINT32_MAX+(j==vacancy ? 0 : USED);
    memcpy(expected,state,sizeof state);
    uint64_t *d=expected+CONN/8;
    d[183]=vacancy<4 ? vacancy : NONE;
    d[185]=1;
    d[184]=262144;
    if (vacancy<4) {
        uint64_t *r=expected+(STREAM+vacancy*368)/8;
        r[0]=USED;
        r[2]=id;
        r[3]=4;
        d[192]=1;
        r[7]=r[11]=r[12]=r[14]=r[15]=NONE;
        r[8]=r[9]=262144;
        d[190]=vacancy;
        d[191]=1;
    } else if (count<6) {
        d[204]++;
        d[205+count/2]=id << (32*(count%2));
    }
    return test_yamux_frame(state,req,actions,&now) || now!=91 ||
        actions[0]!=24 || actions[1]!=24 || actions[2]!=0 ||
        memcmp(before,req,sizeof req) || memcmp(expected,state,sizeof state);
}
enum { ROWS = 4096, SLOT = ROWS+368, LIVE_PEERS = 5632, PEER = LIVE_PEERS+184, LIVE_HEAP = 8192, LIVE_CAP = 65536 };


static int sample(unsigned links, unsigned depth, unsigned owned, unsigned kind, unsigned bits, unsigned mask, unsigned room, unsigned count) {
    static uint64_t state[(LIVE_HEAP+LIVE_CAP)/8], want[(LIVE_HEAP+LIVE_CAP)/8];
    uint64_t q[24], before[1];
    memset(state, 0xa5, sizeof state);
    state[1296/8] = CONN;
    state[1304/8] = 1;
    state[1312/8] = ROWS;
    state[1320/8] = 4;
    state[1328/8] = LIVE_PEERS;
    state[1336/8] = 2;
    state[1464/8] = LIVE_HEAP;
    state[1472/8] = LIVE_CAP;
    for (unsigned i = 0; i < 48; i++) state[1592/8+i] = NONE;
    state[1976/8] = LIVE_CAP;
    for (unsigned i = 0; i < LIVE_CAP; i += 64) state[(LIVE_HEAP+i)/8] = 6;
    for (unsigned i = 0; i < depth; i++)
        state[(LIVE_HEAP+128*i+16)/8] = i+1 == depth ? NONE : LIVE_HEAP+128*(i+1)+16;
    uint64_t *row = state + SLOT/8, *conn = state + CONN/8, *peer = state + PEER/8;
    const unsigned gossip = (kind == 1 || kind == 2);
    q[0] = SLOT;
    q[1] = row[312/8] = (owned & 1) ? LIVE_HEAP+128*depth+16 : 0;
    q[2] = row[288/8] = (owned & 2) ? LIVE_HEAP+128*(depth+(owned & 1))+16 : 0;
    q[3] = 1;
    q[4] = CONN;
    q[5] = (links & 1) ? ROWS+112 : CONN+1520;
    q[6] = (links & 2) ? ROWS+736+120 : 0;
    q[7] = gossip ? PEER : 0;
    q[8] = row[3] = UINT64_C(0x8000000000000000) |
        (mask & 1) | ((mask & 2) << 6) | ((mask & 4) << 2) | ((mask & 8) << 3);
    row[352/8] = (mask & 16) ? 3 : 1;
    row[48/8] = UINT64_C(0xfedcba9876543210);
    q[20] = UINT64_C(0xffffffff00000001);
    q[21] = 7;
    q[9] = row[96/8] = depth ? LIVE_HEAP+128*(depth-1)+16 : NONE;
    q[10] = row[104/8] = depth*16;
    q[11] = 0xffffffff;
    row[0] = UINT64_C(0x1ffffffff);
    row[1] = 0;
    row[4] = kind%4;
    row[7] = kind < 4 ? 1 : NONE;
    row[11] = depth ? LIVE_HEAP+16 : NONE;
    q[12] = row[14] = (links & 2) ? 2 : NONE;
    q[13] = row[15] = (links & 1) ? 0 : NONE;
    conn[1520/8] = (links & 1) ? 0 : 1;
    state[q[5]/8] = 1;
    if (q[6]) state[q[6]/8] = 1;
    q[14] = conn[1528/8] = 1+(links&1)+(links>>1);
    q[15] = conn[1544/8] = (bits & 1) ? 1 : NONE;
    q[16] = NONE;
    q[17] = peer[10] = (bits & 4) ? 1 : 2;
    q[18] = peer[11] = (bits & 8) ? 1 : NONE;
    q[19] = peer[9] = NONE;
    const unsigned flag = 4*((depth+kind+room+count/8)%4);
    const unsigned window = ((depth+kind+mask+count/8)%2);
    const uint64_t len = ((depth+mask+room+count/8)%3) ? 0 : UINT32_C(0xfedcba98);
    header(conn,window,flag,123,len);
    row[8]=NONE-4;
    row[9]=UINT32_MAX;
    const unsigned miss = !(mask%7);
    uint64_t request[] = {CONN}, now = NONE;
    memcpy(before,request,sizeof before);
    row[2] = miss ? 122 : 123;
    if (links&1) state[(ROWS+16)/8]=126;
    if (links&2) {
        state[(ROWS+736+16)/8]=127;
        state[(ROWS+736+112)/8]=NONE;
    }
    memcpy(want, state, sizeof state);
    want[SLOT/8] = q[11];
    want[SLOT/8+11] = NONE;
    want[q[5]/8] = q[12];
    if (q[6]) want[q[6]/8] = q[13];
    want[CONN/8+1528/8]--;
    if (bits & 1) want[CONN/8+1544/8] = NONE;
    if (gossip && (bits & 4)) {
        want[PEER/8+10] = NONE;
        want[PEER/8+9] &= ~UINT64_C(14);
    }
    if (gossip && (bits & 8)) want[PEER/8+11] = NONE;
    const unsigned total = depth+(owned&1)+(owned>>1);
    for (unsigned i = 0; i < total; i++) {
        uint64_t *h = want + (LIVE_HEAP+128*i)/8;
        h[0] = UINT64_C(0x100000006);
        h[1] = i ? 128*(i-1) : NONE;
        h[2] = NONE;
        if (i) want[(LIVE_HEAP+128*(i-1)+16)/8] = 128*i;
        want[1976/8] -= 64;
        want[1592/8+6] = 128*i;
    }
    uint64_t actions[16], expected[16];
    memset(actions, 0x56, sizeof actions);
    actions[0] = 24 + count + room;
    actions[1] = 24;
    actions[2] = count;
    memcpy(expected, actions, sizeof actions);
    uint64_t *dst = expected + 3 + count/8;
    if (kind%4 == 3 && (mask & 2) && (mask & 12) != 12 && room >= 24) {
        expected[2] += 24;
        dst[0] = 24;
        dst[1] = 15;
        dst[2] = q[20];
    } else if (kind%4 == 0 && (mask & 17) == 17 && room >= 32) {
        expected[2] += 32;
        dst[0] = 32;
        dst[1] = 12;
        dst[2] = row[48/8];
        dst[3] = q[21];
    }
    if (miss || (!window && len) || flag < 8) {
        memcpy(want, state, sizeof state);
        memcpy(expected, actions, sizeof actions);
        if (!miss && (window || !len) && flag == 4 && !(mask & 8)) {
            const unsigned notify = kind%4 == 3 && (mask & 2);
            if (!notify || room >= 24)
                want[SLOT/8+3] |= 64 | ((mask & 4) ? 256 : 0) | (kind%4 < 2 ? 8 : 0);
            if (notify && room >= 24) {
                expected[2] += 24;
                dst[0] = 24;
                dst[1] = 14;
                dst[2] = q[20];
            }
        }
    }
    want[CONN/8+1464/8] = !window && len && !miss ? 1 : NONE;
    if (!window) want[CONN/8+1472/8] = len;
    if (window && !miss) want[SLOT/8+8] += len;
    want[CONN/8+1480/8] = flag;
    return test_yamux_frame(state, request, actions,&now) || now != NONE || memcmp(actions, expected, sizeof actions) || memcmp(request,before,sizeof before) ||
           memcmp(state, want, sizeof state);
}

int main(void) {
    unsigned cases = 0;
    for (unsigned m=0;m<10;++m)
        for (unsigned d=0;d<(m<5 ? 5u : 1u);++d)
            for (unsigned i=0;i<10;++i)
                for (unsigned f=0;f<16;++f) {
                    if (run(m,d,i,f)) return 1;
                    cases++;
                }
    for (unsigned n=0;n<=6;++n)
        for (unsigned bit=0;bit<=1;++bit)
            for (unsigned value=0;value<=2;++value) {
                if (ping(n,bit,value ? (value==1 ? 0x81234567 : UINT32_MAX) : 0)) return 1;
                cases++;
            }
    for (unsigned v=0;v<=4;++v)
        for (unsigned k=0;k<=6;++k)
            for (unsigned id=0;id<2;++id) {
                if (create(v,k,id ? 4294967295u : 1)) {
                    fprintf(stderr,"FAIL YamuxFrame create %u %u %u\n",v,k,id);
                    return 1;
                }
                cases++;
            }
    const unsigned room[] = {0, 23, 24, 31, 32, 64};
    for (unsigned depth = 0; depth < 5; depth++)
        for (unsigned kind = 0; kind < 8; kind++)
            for (unsigned mask = 0; mask < 32; mask++)
                for (unsigned i = 0; i < 6; i++)
                    for (unsigned count = 0; count <= 24; count += 24) {
                        if (sample((depth+i)%4, depth, mask%4, kind, mask%16, mask, room[i], count)) {
                            fprintf(stderr, "FAIL YamuxFrame %u %u %u %u %u\n", depth, kind, mask, room[i], count);
                            return 1;
                        }
                        cases++;
                    }
    printf("YamuxFrame %u cases passed\n", cases);
    return 0;
}
