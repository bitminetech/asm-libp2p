#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_seen_add(uint64_t *, const uint64_t *, uint64_t *);

static uint64_t digest(const unsigned char *id, unsigned n) {
    uint64_t h = UINT64_C(0xcbf29ce484222325);
    for (unsigned j = 0; j < n; j++) h = (h ^ id[j]) * UINT64_C(0x100000001b3);
    return h;
}

static int sample(unsigned n, unsigned head, unsigned used, unsigned length) {
    enum { START = 2048, WORDS = (START + 104*8)/8 + 2 };
    uint64_t state[WORDS], want[WORDS], before[15], out[] = {13, UINT64_MAX, 17};
    const unsigned slots = 2*n, index = START + 96*n, oldest = (head+n-used)%n;
    uint64_t q[15] = {index, slots, 0, head, slots, head, 96, length};
    unsigned char *id = (unsigned char *)(q+8);
    for (unsigned j = 0; j < length; j++) id[j] = (unsigned char)(255 - 19*j);
    q[2] = digest(id, length);
    q[12] = UINT64_MAX - length;
    q[13] = (length + head) % 2;
    q[14] = UINT32_MAX - used;
    memcpy(before, q, sizeof q);
    memset(state, 0xa7, sizeof state);
    state[0] = index + 4*slots;
    state[1368/8] = START;
    state[1376/8] = n;
    state[1384/8] = index;
    state[1528/8] = head;
    state[1536/8] = used;
    uint32_t cells[16] = {0};
    const unsigned home = (unsigned)(q[2] % slots);
    /* Force one probe cluster, including clusters crossing slot zero. */
    unsigned candidate = 0;
    for (unsigned j = 0; j < used; ++j) {
        unsigned row = (oldest+j)%n;
        unsigned char key;
        do {
            if (candidate == 255) return 1;
            key = (unsigned char)candidate++;
        } while (digest(&key, 1) % slots != home);
        state[START/8+row*12] = 1;
        state[START/8+row*12+1] = key;
        cells[(home+j)%slots] = row+1;
    }
    memcpy(state+index/8, cells, slots*4);
    memcpy(want, state, sizeof state);
    unsigned count = used < n ? used+1 : n;
    want[1528/8] = (head+1)%n;
    want[1536/8] = count;
    /* Rebuild the expected index in chronological order, independently of deletion. */
    memset(cells, 0, sizeof cells);
    for (unsigned j = 0; j < count; j++)
        cells[(home+j)%slots] = (head+1+n-count+j)%n+1;
    memcpy(want+index/8, cells, slots*4);
    uint64_t *row = want+START/8+head*12;
    memset(row, 0, 96);
    row[0] = length;
    memcpy(row+1, id, length);
    row[5] = q[12];
    row[6] = q[13];
    row[8] = q[14];
    return test_seen_add(state, q, out+1) || out[0] != 13 || out[1] != head || out[2] != 17 ||
           memcmp(before, q, sizeof q) || memcmp(state, want, sizeof state);
}

int main(void) {
    unsigned cases = 0;
    for (unsigned n = 1; n <= 8; n++)
        for (unsigned head = 0; head < n; head++)
            for (unsigned used = 0; used <= n; used++)
                for (unsigned length = 1; length <= 32; length++) {
                    if (sample(n, head, used, length)) {
                        fprintf(stderr, "FAIL SeenAdd %u %u %u %u\n", n, head, used, length);
                        return 1;
                    }
                    cases++;
                }
    printf("SeenAdd %u cases passed\n", cases);
    return 0;
}
