#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_on_stream_write(void *, const uint64_t *, uint64_t *);

enum { BASE = 4096, CAP = 65536, SLOT = 2048, SIZE = (BASE + CAP)/8 + 2 };
#define NIL UINT64_MAX
#define LIVE (UINT64_C(1) << 32)

static uint64_t actual[SIZE], expected[SIZE], cases;

static int check(unsigned mode, unsigned order, unsigned bytes, unsigned cap,
                 unsigned room, unsigned seed) {
    uint64_t input[40], event[40], output[16], actions[16];
    uint64_t *state = expected + 1, *row = state + SLOT/8;
    uint64_t *first = state + 1592/8, *heap = state + BASE/8;
    const uint64_t generation = 0x80000007;
    const uint64_t handle = ((generation + (mode == 2)) << 32) | (mode == 1);
    const uint64_t flags = (mode == 5 ? 0 : 128) | (mode == 6 ? 8 : 0) |
                           (mode == 7 ? 32 : 0) | (mode == 8 ? 0x201 : 0);
    memset(input, 0xa5, sizeof input);
    input[2] = 10;
    input[3] = handle;
    input[4] = bytes;
    for (unsigned i = 0; i < bytes; ++i) ((uint8_t *)(input+5))[i] = (uint8_t)(37*i+seed);
    memcpy(event, input, sizeof input);
    memset(actions, 0xb7, sizeof actions);
    actions[1] = 40+room;
    actions[2] = 24;
    actions[3] = 16;
    memcpy(output, actions, sizeof output);
    memset(expected, 0x9d, sizeof expected);
    state[720/8] = cap;
    state[1312/8] = SLOT;
    state[1320/8] = 1;
    state[1464/8] = BASE;
    state[1472/8] = CAP;
    state[1976/8] = CAP;
    row[0] = generation | (mode == 3 ? 0 : LIVE);
    row[3] = flags;
    row[4] = mode == 4 ? 2 : 3;
    row[11] = row[12] = NIL;
    row[13] = 0;
    for (unsigned i = 6; i <= 16; ++i) first[i] = NIL;
    if (order <= 16) {
        first[order] = 0;
        state[1976/8] -= 1U << order;
        heap[0] = LIVE + order;
        heap[1] = heap[2] = NIL;
    }
    memcpy(actual, expected, sizeof expected);
    if ((mode == 0 || mode == 8) && bytes) {
        unsigned need = 6;
        while ((1U << need) < bytes+40) ++need;
        if (bytes > cap || need > order || order > 16) {
            row[3] = (flags | 32) & ~UINT64_C(128);
            if (room >= 24) {
                actions[3] += 24;
                actions[6] = 24;
                actions[7] = 15;
                actions[8] = handle;
            }
        } else {
            first[order] = NIL;
            for (unsigned i = order; i > need;) {
                unsigned upper = 1U << --i;
                first[i] = upper;
                heap[upper/8] = LIVE+i;
                heap[upper/8+1] = heap[upper/8+2] = NIL;
            }
            heap[0] = need;
            heap[2] = NIL;
            heap[3] = bytes;
            heap[4] = 0;
            state[1976/8] += 1U << need;
            row[11] = row[12] = BASE+16;
            row[13] = bytes;
            memcpy(heap+5, input+5, bytes);
        }
    }
    ++cases;
    return test_on_stream_write(actual+1, event+1, output+1) != 0 ||
        memcmp(input, event, sizeof input) || memcmp(actions, output, sizeof output) ||
        memcmp(actual, expected, sizeof actual);
}

int main(void) {
    const unsigned sizes[] = {0,1,7,8,9,23,24,25,87,88,89,217};
    const unsigned orders[] = {6,16,17}, rooms[] = {23,24,32};
    for (unsigned m = 0; m < 9; ++m)
        for (unsigned i = 0; i < sizeof sizes/sizeof *sizes; ++i)
            for (unsigned j = 0; j < 3; ++j)
                for (unsigned k = 0; k < 3; ++k)
                    for (unsigned seed = 17; seed <= 18; ++seed) {
                        unsigned n = sizes[i], caps[] = {n ? n-1 : 0,n,n+1};
                        for (unsigned l = 0; l < 3; ++l)
                            if (check(m,orders[j],n,caps[l],rooms[k],seed)) {
                                fprintf(stderr,"stream write mismatch %u %u %u %u %u %u\n",
                                        m,orders[j],n,caps[l],rooms[k],seed);
                                return 1;
                            }
                    }
    printf("on-stream-write: %llu cases passed\n", (unsigned long long)cases);
    return 0;
}
