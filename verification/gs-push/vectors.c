#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_gs_push(void *, uint64_t *);

enum { BASE = 4096, CAP = 65536, HEAP = 1464, SIZE = 1472, HEAD = 1592, USED = 1976 };
#define NIL UINT64_MAX
#define MARK (UINT64_C(1) << 32)

static uint64_t arena[(BASE+CAP)/8+2], reference[(BASE+CAP)/8+2];
static uint64_t *const s = arena+1;
static uint64_t *const r = reference+1;

static uint64_t *block(uint64_t *state, unsigned off) {
    return state + (BASE + off)/8;
}

static int run(uint64_t st, uint64_t flags, unsigned route, uint64_t backlog,
               uint64_t length, unsigned mode) {
    const unsigned stream = 2048 + 368*route;
    const int merge = mode == 2;
    const int accept = st == 1 && (flags & 2) && route != 2 && backlog <= 16;
    uint64_t words[] = {MARK, 4112, 3072, NIL};
    memset(arena, 0x5a, sizeof arena);
    s[HEAP/8] = BASE;
    s[SIZE/8] = CAP;
    s[USED/8] = merge ? 32768 : CAP;
    for (unsigned j = 0; j < 48; ++j) s[HEAD/8+j] = NIL;
    block(s, 0)[0] = 15;
    block(s, 0)[2] = NIL;
    block(s, 0)[3] = length;
    block(s, 32768)[0] = (merge ? MARK : 0) + 15;
    block(s, 32768)[1] = block(s, 32768)[2] = NIL;
    if (merge) s[HEAD/8+15] = 32768;
    s[3072/8] = st*MARK + UINT32_MAX;
    s[(3072+72)/8] = flags;
    s[(3072+80)/8] = route == 2 ? NIL : route;
    s[1312/8] = 2048;
    s[720/8] = 16;
    if (route != 2) {
        s[(stream+88)/8] = s[(stream+96)/8] = mode == 1 ? 36880 : NIL;
        s[(stream+104)/8] = backlog;
    }
    memcpy(reference, arena, sizeof arena);
    if (accept) {
        r[(mode == 1 ? 36880 : stream+88)/8] = 4112;
        r[(stream+96)/8] = 4112;
        r[(stream+104)/8] += length;
    } else {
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
    return test_gs_push(s, words+1) || words[0] != MARK || words[1] != 4112 ||
        words[2] != (uint64_t)accept || words[3] != NIL || memcmp(arena, reference, sizeof arena);
}

int main(void) {
    const uint64_t states[] = {0,1,2,UINT32_MAX}, flags[] = {0,1,2,3,NIL};
    const uint64_t backlog[] = {0,15,16,17,NIL}, lengths[] = {0,1,32728};
    unsigned count = 0;
    for (unsigned st = 0; st < 4; ++st)
        for (unsigned f = 0; f < 5; ++f)
            for (unsigned route = 0; route < 3; ++route)
                for (unsigned b = 0; b < 5; ++b)
                    for (unsigned n = 0; n < 3; ++n)
                        for (unsigned m = 0; m < 3; ++m) {
                            if (run(states[st], flags[f], route, backlog[b], lengths[n], m)) {
                                fprintf(stderr, "gossip queue case %u failed\n", count);
                                return 1;
                            }
                            ++count;
                        }
    printf("PASS %u gossip queue cases\n", count);
    return 0;
}
