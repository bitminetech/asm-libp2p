#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_mc_put(uint64_t *, const uint64_t *);

static uint64_t digest(const unsigned char *id, unsigned n) {
    uint64_t h = UINT64_C(0xcbf29ce484222325);
    for (unsigned j = 0; j < n; j++) h = (h ^ id[j]) * UINT64_C(0x100000001b3);
    return h;
}

static int sample(unsigned n, unsigned head, unsigned used, unsigned length) {
    enum { START = 2048, MAX_SIZE = START + 8*(80+8*2048+8) + 65536 };
    static uint64_t state[MAX_SIZE/8+2], want[MAX_SIZE/8+2];
    const unsigned tx = length == 32 && head == 0 && used == n ? 2048 : 1+(head+length)%5;
    const unsigned stride = 80+8*tx, slots = 2*n, index = START + stride*n;
    const unsigned heap = index + 4*slots, oldest = (head+n-used)%n;
    const unsigned release = used == n && length%3 != 0, merge = release && length%3 == 2;
    const size_t bytes = heap + 65536 + 16;
    uint64_t q[20] = {index, slots, 0, head, release ? heap+16 : 0, slots, head, stride,
                      START+head*stride, length}, before[20];
    unsigned char *id = (unsigned char *)(q+10);
    for (unsigned j = 0; j < length; j++) id[j] = (unsigned char)(255 - 19*j);
    q[2] = digest(id, length);
    q[14] = UINT32_MAX-used;
    q[15] = heap+256+16;
    q[16] = length;
    q[17] = UINT64_MAX-length;
    q[18] = 0x13579;
    q[19] = 0x24680;
    memcpy(before, q, sizeof q);
    memset(state, 0xa7, bytes);
    state[0] = heap+65536;
    state[1392/8] = START;
    state[1400/8] = n;
    state[1408/8] = index;
    state[1416/8] = stride;
    state[1544/8] = head;
    state[1552/8] = used;
    state[1568/8] = q[17];
    state[1464/8] = heap;
    state[1472/8] = 65536;
    state[1976/8] = merge ? 65472 : 65536;
    for (unsigned j = 0; j < 48; ++j) state[1592/8+j] = UINT64_MAX;
    for (unsigned j = heap; j < heap+65536; j += 64) state[j/8] = 6;
    if (merge) {
        state[1592/8+6] = 64;
        state[heap/8+8] = UINT64_C(0x100000006);
        state[heap/8+9] = state[heap/8+10] = UINT64_MAX;
    }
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
        state[START/8+row*(stride/8)] = 1;
        state[START/8+row*(stride/8)+1] = key;
        state[START/8+row*(stride/8)+6] = row == head ? q[4] : 0;
        state[START/8+row*(stride/8)+9] = 1;
        cells[(home+j)%slots] = row+1;
    }
    memcpy(state+index/8, cells, slots*4);
    memcpy(want, state, bytes);
    unsigned count = used < n ? used+1 : n;
    want[1544/8] = (head+1)%n;
    want[1552/8] = count;
    /* Rebuild the expected index in chronological order, independently of deletion. */
    memset(cells, 0, sizeof cells);
    for (unsigned j = 0; j < count; j++)
        cells[(home+j)%slots] = (head+1+n-count+j)%n+1;
    memcpy(want+index/8, cells, slots*4);
    uint64_t *row = want+START/8+head*(stride/8);
    memset(row, 0, stride);
    row[0] = length;
    memcpy(row+1, id, length);
    memcpy(row+5, q+14, 32);
    row[9] = 1;
    if (release) {
        want[1976/8] -= 64;
        want[heap/8] = UINT64_C(0x100000006) + merge;
        want[heap/8+1] = want[heap/8+2] = UINT64_MAX;
        if (merge) {
            want[1592/8+6] = UINT64_MAX;
            want[heap/8+8] = 6;
        }
        want[1592/8+6+merge] = 0;
    }
    return test_mc_put(state, q) ||
           memcmp(before, q, sizeof q) || memcmp(state, want, bytes);
}

int main(void) {
    unsigned cases = 0;
    for (unsigned n = 1; n <= 8; n++)
        for (unsigned head = 0; head < n; head++)
            for (unsigned used = 0; used <= n; used++)
                for (unsigned length = 1; length <= 32; length++) {
                    if (sample(n, head, used, length)) {
                        fprintf(stderr, "FAIL McPut %u %u %u %u\n", n, head, used, length);
                        return 1;
                    }
                    cases++;
                }
    printf("McPut %u cases passed\n", cases);
    return 0;
}
