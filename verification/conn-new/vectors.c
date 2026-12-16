#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_conn_new(uint64_t *, const uint64_t *, uint64_t *);

enum { ROW = 1680, TABLE = 2048, HEAP = 7168, WORDS = (HEAP + (1<<18))/8 + 2 };
static uint64_t actual[WORDS], expected[WORDS];

static int check(unsigned vacancy, unsigned mode, unsigned seed, uint64_t flags) {
    const uint64_t top = mode == 1 ? 16 : 18, capacity = UINT64_C(1)<<top;
    const uint64_t nil = UINT64_MAX, phase = UINT64_C(1)<<32;
    const uint64_t count = vacancy == 4 ? 0 : 3;
    const uint64_t gen = seed == 2 ? UINT32_MAX : seed * 111;
    const uint64_t now = seed == 2 ? nil-3 : seed*47;
    uint64_t req[] = {0xa711,flags,now,0x701}, out[] = {0xb123,0xcd11,0x456};
    memset(expected, 0x9d, sizeof expected);
    uint64_t *state = expected+1;
    state[704/8] = 31;
    state[1296/8] = TABLE;
    state[1304/8] = count;
    state[1464/8] = HEAP;
    state[1472/8] = capacity;
    state[1584/8] = vacancy < count ? count-1 : count;
    for (unsigned i=0; i<count; ++i)
        state[(TABLE+i*ROW)/8] = gen + (i == vacancy ? 0 : 3*phase);
    uint64_t *head = state+1592/8, *heap = state+HEAP/8;
    for (unsigned i=6; i<=top; ++i) head[i] = nil;
    unsigned order = mode == 5 ? 18 : mode == 1 ? 16 : 17;
    uint64_t pos = mode == 3 ? capacity/2 : 0;
    uint64_t used = capacity;
    if (mode) {
        uint64_t *p = heap+pos/8;
        head[order] = pos;
        used -= UINT64_C(1)<<order;
        p[0] = phase+order;
        p[1] = p[2] = nil;
        if (mode == 4) {
            p[1] = capacity/2;
            uint64_t *other = heap+capacity/16;
            other[0] = phase+order;
            other[1] = nil;
            other[2] = pos;
            used -= UINT64_C(1)<<order;
        }
    }
    state[1976/8] = used;
    memcpy(actual,expected,sizeof actual);
    uint64_t result = 0;
    if (vacancy < count) {
        result = TABLE+vacancy*ROW;
        uint64_t *row = state+result/8;
        memset(row,0,ROW);
        row[0] = phase | (uint32_t)(gen+1);
        if (!(flags & 1024)) {
            if (mode < 2) {
                row[0] &= UINT32_MAX;
                result = 0;
            } else {
                uint64_t *p = heap+pos/8;
                head[order] = p[1];
                if (p[1] != nil) heap[p[1]/8+2] = nil;
                if (order == 18) {
                    uint64_t *upper = heap+capacity/16;
                    head[17] = capacity/2;
                    upper[0] = phase+17;
                    upper[1] = upper[2] = nil;
                }
                p[0] = 17;
                state[1976/8] += UINT64_C(1)<<17;
                row[128/8] = HEAP+pos+16;
            }
        }
        if (result) {
            row[1] = flags;
            row[2] = row[1520/8] = row[1464/8] = row[1544/8] = nil;
            row[64/8] = now+31;
            ++state[1584/8];
        }
    }
    return test_conn_new(actual+1,req+1,out+1) || out[1]!=result ||
        out[0]!=0xb123 || out[2]!=0x456 || req[0]!=0xa711 || req[1]!=flags ||
        req[2]!=now || req[3]!=0x701 || memcmp(actual,expected,sizeof actual);
}

int main(void) {
    unsigned cases = 0;
    for (unsigned vacancy=0; vacancy<5; ++vacancy)
        for (unsigned mode=0; mode<6; ++mode)
            for (unsigned seed=0; seed<3; ++seed)
                for (unsigned j=0; j<4; ++j) {
                    if (check(vacancy,mode,seed,(j/2)*1024+j%2)) {
                        fprintf(stderr,"conn-new mismatch %u %u %u %u\n",vacancy,mode,seed,j);
                        return 1;
                    }
                    ++cases;
                }
    printf("conn-new: %u cases passed\n",cases);
    return 0;
}
