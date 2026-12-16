#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_chunk_take(void *, uint64_t *, void *);

enum { BASE = 4096, CAP = 65536, HEAP = 1464, SIZE = 1472, HEAD = 1592, USED = 1976 };
#define NIL UINT64_MAX
#define MARK (UINT64_C(1) << 32)

static uint64_t arena[(BASE+CAP)/8+2], reference[(BASE+CAP)/8+2];
static uint64_t *const s = arena+1;
static uint64_t *const r = reference+1;

static uint64_t *block(uint64_t *state, unsigned off) {
    return state + (BASE + off)/8;
}

static uint64_t output[4096], expected[4096];

static int run(unsigned len, unsigned sent, uint64_t limit, unsigned shift, unsigned mode) {
    const int merge = mode == 2;
    const uint64_t next = mode == 1 ? 36880 : NIL;
    const uint64_t n = len-sent < limit ? len-sent : limit;
    uint64_t words[] = {MARK, 4112, limit, 2048, shift, NIL};
    memset(output, 0xd3, sizeof output);
    memset(expected, 0xd3, sizeof expected);
    memset(arena, 0x5a, sizeof arena);
    s[HEAP/8] = BASE;
    s[SIZE/8] = CAP;
    s[USED/8] = merge ? 32768 : CAP;
    for (unsigned j = 0; j < 48; ++j) s[HEAD/8+j] = NIL;
    block(s, 0)[0] = 15;
    block(s, 0)[2] = next;
    block(s, 0)[3] = len;
    block(s, 0)[4] = sent;
    unsigned char *data = (unsigned char *)(block(s, 0)+5);
    for (unsigned i = 0; i < len; ++i) data[i] = (unsigned char)(i*37+9);
    block(s, 32768)[0] = (merge ? MARK : 0) + 15;
    block(s, 32768)[1] = block(s, 32768)[2] = NIL;
    if (merge) s[HEAD/8+15] = 32768;
    s[2136/8] = 4112;
    s[2144/8] = mode == 1 ? next : 4112;
    s[2152/8] = len-sent+(mode == 1 ? 17 : 0);
    memcpy(reference, arena, sizeof arena);
    memcpy((unsigned char *)(expected+1)+shift, data+sent, n);
    r[4128/8] += n;
    r[2152/8] -= n;
    if (sent+n == len) {
        r[2136/8] = next;
        if (next == NIL) r[2144/8] = NIL;
        const unsigned k = merge ? 16 : 15;
        r[USED/8] -= 32768;
        if (merge) {
            block(r, 32768)[0] = 15;
            r[HEAD/8+15] = NIL;
        }
        block(r, 0)[0] = MARK+k;
        block(r, 0)[1] = block(r, 0)[2] = NIL;
        r[HEAD/8+k] = 0;
    }
    return test_chunk_take(s, words+1, output+1) || words[0] != MARK || words[1] != 4112 ||
        words[2] != n || words[3] != 2048 || words[4] != shift || words[5] != NIL ||
        memcmp(arena, reference, sizeof arena) || memcmp(output, expected, sizeof output);
}

int main(void) {
    const unsigned lengths[] = {0,1,7,8,9,63,257,32728};
    unsigned cases = 0;
    for (unsigned i = 0; i < 8; ++i) {
        const unsigned len = lengths[i], positions[] = {0,len/2,len ? len-1 : 0,len};
        for (unsigned j = 0; j < 4; ++j) {
            const unsigned sent = positions[j];
            const uint64_t limits[] = {0,1,8,len-sent,len+1,NIL};
            for (unsigned k = 0; k < 6; ++k)
                for (unsigned shift = 0; shift < 8; ++shift)
                    for (unsigned mode = 0; mode < 3; ++mode) {
                        if (run(len, sent, limits[k], shift, mode)) {
                            fprintf(stderr, "chunk delivery case %u failed\n", cases);
                            return 1;
                        }
                        ++cases;
                    }
        }
    }
    printf("PASS %u chunk delivery cases\n", cases);
    return 0;
}
