#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_stream_open(uint64_t *, const uint64_t *, uint64_t *);

enum { CONN = 2048, TABLE = 4096, PEERS = 6144, HEAP = 8192, CAP = 65536, WORDS = (HEAP+CAP)/8+2 };
static uint64_t actual[WORDS], expected[WORDS];
#define NONE UINT64_MAX
#define USED (UINT64_C(1)<<32)

static void release(uint64_t *state, unsigned pos, unsigned order) {
    uint64_t *p = state + (HEAP+pos)/8;
    uint64_t *head = state + 1592/8 + order;
    p[0] = USED+order;
    p[1] = *head;
    p[2] = NONE;
    if (*head != NONE) state[(HEAP+*head)/8+2] = pos;
    *head = pos;
    state[1976/8] -= UINT64_C(1)<<order;
}

static void enqueue(uint64_t *state, uint64_t *row, const char *message) {
    unsigned n = (unsigned)strlen(message);
    uint64_t *head = state + 1592/8 + 6, pos = *head;
    uint64_t *p = state + (HEAP+pos)/8;
    *head = p[1];
    if (*head != NONE) state[(HEAP+*head)/8+2] = NONE;
    p[0] = 6;
    p[2] = NONE;
    p[3] = n+2;
    p[4] = 0;
    unsigned char *frame = (unsigned char *)(p+5);
    frame[0] = (unsigned char)(n+1);
    memcpy(frame+1, message, n);
    frame[n+1] = 10;
    if (row[12] == NONE) row[11] = HEAP+pos+16;
    else state[row[12]/8] = HEAP+pos+16;
    row[12] = HEAP+pos+16;
    row[13] += n+2;
    state[1976/8] += 64;
}

static int sample(unsigned flags, unsigned mode, unsigned slots, unsigned room,
                  unsigned seed, unsigned config) {
    memset(expected, 0x9d, sizeof expected);
    uint64_t *s = expected+1, *c = s+CONN/8;
    uint64_t id = seed == 0 ? 0 : seed == 1 ? 77 : NONE;
    uint64_t gen = seed == 2 ? UINT32_MAX : seed*113;
    uint64_t list = config == 3 ? HEAP+1024+16 : 0;
    uint64_t tag = list ? id : 0;
    uint64_t req[] = {0x9ec1,CONN,list ? 3 : 2,tag,list,list ? 1 : config+1,0x7523};
    uint64_t saved[7], out[] = {0x9ffe,NONE,0x1234};
    memcpy(saved,req,sizeof req);
    s[1296/8] = CONN;
    s[1304/8] = 1;
    s[1312/8] = TABLE;
    s[1320/8] = 4;
    s[1328/8] = PEERS;
    s[1336/8] = 2;
    s[1464/8] = HEAP;
    s[1472/8] = CAP;
    s[1976/8] = CAP;
    s[1160/8] = config >= 1;
    s[1208/8] = config >= 2;
    for (unsigned i=0; i<48; ++i) s[1592/8+i]=NONE;
    for (unsigned i=0; i<CAP; i+=64) s[(HEAP+i)/8]=6;
    for (unsigned i=room; i>0; --i) release(s,128*(i-1),6);
    const char *app = "/my/proto/0.1";
    if (list) {
        s[list/8-2]=8;
        s[list/8]=strlen(app);
        memcpy(s+list/8+1,app,strlen(app));
    }
    const uint64_t head = mode == 0 ? NONE : (slots == 0 ? 1 : 0);
    c[1] = (flags&1 ? 2 : 0) + (flags&2 ? 1024 : 0);
    c[2] = seed == 2 ? NONE : seed;
    c[1488/8] = id;
    c[1520/8] = head;
    c[1528/8] = mode == 2 ? 256 : mode;
    c[1464/8] = c[1544/8] = head;
    for (unsigned i=0; i<4; ++i) {
        s[(TABLE+368*i)/8] = gen + (i==slots ? 0 : USED);
        s[(TABLE+368*i+120)/8] = NONE;
    }
    memcpy(actual,expected,sizeof expected);
    uint64_t result = 0;
    if (!(flags&2)) c[1488/8] += (flags&1) ? 2 : 1;
    if (slots < 4 && mode != 2) {
        uint64_t offset = TABLE+368*slots;
        uint64_t *row = s+offset/8;
        memset(row,0,368);
        row[0] = USED+(uint32_t)(gen+1);
        row[2] = flags&2 ? 0 : id;
        row[3] = 3;
        row[6] = tag;
        row[7] = c[2];
        row[8] = row[9] = 262144;
        row[11] = row[12] = row[15] = NONE;
        row[14] = head;
        row[36] = list;
        row[37] = req[5];
        row[44] = req[2];
        if (room) enqueue(s,row,"/multistream/1.0.0");
        if (room >= 2) {
            const char *gossip[] = {"/meshsub/1.1.0","/meshsub/1.2.0","/meshsub/1.3.0"};
            enqueue(s,row,list ? app : gossip[config]);
            result = offset;
            c[1520/8] = slots;
            c[1528/8]++;
            if (head != NONE) s[(TABLE+368*head+120)/8] = slots;
        } else {
            row[0] -= USED;
            row[11] = NONE;
            if (room) release(s,0,6);
        }
    }
    if (!result && list) release(s,1024,8);
    uint64_t status = test_stream_open(actual+1,req+1,out+1);
    if (status || out[0]!=0x9ffe || out[1]!=result || out[2]!=0x1234 ||
        memcmp(saved,req,sizeof req) || memcmp(actual,expected,sizeof actual)) {
        fprintf(stderr,"status %llu offset %llu expected %llu\n",
                (unsigned long long)status,(unsigned long long)out[1],(unsigned long long)result);
        for (unsigned i=0;i<WORDS;++i) if (actual[i]!=expected[i]) {
            fprintf(stderr,"byte %d got %llx expected %llx\n",(int)i*8-8,
                    (unsigned long long)actual[i],(unsigned long long)expected[i]);
            break;
        }
        return 1;
    }
    return 0;
}

int main(void) {
    unsigned count=0;
    for (unsigned f=0; f<4; ++f)
    for (unsigned m=0; m<3; ++m)
    for (unsigned i=0; i<5; ++i)
    for (unsigned r=0; r<4; ++r)
    for (unsigned s=0; s<3; ++s)
    for (unsigned c=0; c<4; ++c) {
        if (sample(f,m,i,r,s,c)) {
            fprintf(stderr,"stream-open mismatch %u %u %u %u %u %u\n",f,m,i,r,s,c);
            return 1;
        }
        ++count;
    }
    printf("PASS %u stream-open cases\n",count);
    return 0;
}
