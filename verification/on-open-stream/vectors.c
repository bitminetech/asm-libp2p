#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_on_open_stream(uint64_t *, const uint64_t *, uint64_t *);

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
                  unsigned seed, unsigned route, unsigned space) {
    memset(expected, 0x9d, sizeof expected);
    uint64_t *s = expected+1, *c = s+CONN/8;
    uint64_t id = seed == 0 ? 0 : seed == 1 ? 77 : NONE;
    uint64_t gen = seed == 2 ? UINT32_MAX : seed*113;
    uint64_t index = seed%2, tag = id, list = HEAP+1040;
    uint64_t *peer = s+(PEERS+184*index)/8;
    const char *app = "/my/proto/0.1";
    uint64_t handle = 7*USED+(route == 1 ? 2 : index);
    uint64_t req[24] = {0x9ec1,176,9,handle,tag,1,0}, saved[24];
    req[6] = strlen(app);
    memcpy(req+7,app,strlen(app));
    req[23] = 0x7523;
    uint64_t actions[16], actualActions[16];
    memset(actions,0x3e,sizeof actions);
    uint64_t *a = actions+1;
    a[1] = space == 2 ? 32 : 24;
    a[2] = seed*8;
    a[0] = a[1]+a[2]+(space ? 32 : 24);
    memcpy(actualActions,actions,sizeof actions);
    peer[0] = (route == 2 ? 2 : 1)*USED+(route == 3 ? 8 : 7);
    peer[1] = 0;
    c[0] = (route == 4 ? 5 : 6)*USED+123;
    memcpy(saved,req,sizeof req);
    s[0] = HEAP+CAP;
    s[1296/8] = CONN;
    s[1304/8] = 1;
    s[1312/8] = TABLE;
    s[1320/8] = 4;
    s[1328/8] = PEERS;
    s[1336/8] = 2;
    s[1464/8] = HEAP;
    s[1472/8] = CAP;
    s[1976/8] = CAP;
    for (unsigned i=0; i<48; ++i) s[1592/8+i]=NONE;
    for (unsigned i=0; i<CAP; i+=64) s[(HEAP+i)/8]=6;
    for (unsigned i=room; i>0; --i) release(s,128*(i-1),6);
    if (route != 5) release(s,1024,8);
    const uint64_t head = mode == 0 ? NONE : (slots == 0 ? 1 : 0);
    c[1] = (flags&1 ? 2 : 0) + (flags&2 ? 1024 : 0);
    c[2] = index;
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
    if (route == 0) {
        s[1592/8+8] = NONE;
        s[1976/8] += 256;
        s[list/8-2] = 8;
        memcpy(s+list/8,req+6,136);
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
            row[37] = 1;
            row[44] = 3;
            if (room) enqueue(s,row,"/multistream/1.0.0");
            if (room >= 2) {
                enqueue(s,row,app);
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
    }
    if (!result && space) {
        uint64_t *record = a+(a[1]+a[2])/8;
        a[2] += 32;
        record[0] = 32;
        record[1] = 12;
        record[2] = tag;
        record[3] = route > 0 && route < 5 ? 6 : 4;
    }
    uint64_t status = test_on_open_stream(actual+1,req+1,actualActions+1);
    if (status || memcmp(actions,actualActions,sizeof actions) ||
            memcmp(saved,req,sizeof req) || memcmp(actual,expected,sizeof actual)) {
        fprintf(stderr,"status %llu route %u space %u\n",(unsigned long long)status,route,space);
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
    for (unsigned c=0; c<6; ++c)
    for (unsigned w=0;w<3;++w) {
        if (sample(f,m,i,r,s,c,w)) {
            fprintf(stderr,"on-open-stream mismatch %u %u %u %u %u %u\n",f,m,i,r,s,c);
            return 1;
        }
        ++count;
    }
    printf("PASS %u on-open-stream cases\n",count);
    return 0;
}
