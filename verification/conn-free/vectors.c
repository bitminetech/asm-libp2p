#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_conn_free(void *, const uint64_t *);

enum { BASE = 4096, CAP = 65536, HEAP = 1464, SIZE = 1472, HEAD = 1592, USED = 1976 };
#define NIL UINT64_MAX
#define MARK (UINT64_C(1) << 32)

static uint64_t arena[(BASE+CAP)/8+2], reference[(BASE+CAP)/8+2];
static uint64_t *const s = arena+1;
static uint64_t *const r = reference+1;

static uint64_t *block(uint64_t *state, unsigned off) {
    return state + (BASE + off)/8;
}

static void link_free(unsigned level, unsigned off, uint64_t prev, uint64_t next) {
    uint64_t *b = block(s, off);
    b[0] = MARK + level;
    b[1] = next;
    b[2] = prev;
    if (prev == NIL) s[HEAD/8 + level] = off;
    s[USED/8] -= 1u << level;
}

/* Start with a fully allocated heap. Arrange a chain of free siblings on
 * either side of the released block. Independent lists exercise predecessor
 * and successor repair and insertion before an existing head. */
static int run(unsigned order, unsigned last, unsigned direction, unsigned mode) {
    memset(arena, 0x5a, sizeof arena);
    s[HEAP/8] = BASE;
    s[SIZE/8] = s[USED/8] = CAP;
    for (unsigned j = 0; j < 48; ++j) s[HEAD/8 + j] = NIL;
    for (unsigned i = 0; i < CAP; i += 1u << order) block(s, i)[0] = order;
    const unsigned pos = (direction & ((1u << last)-1)) & ~((1u << order)-1);
    const int extra = last <= 12;
    for (unsigned j = order; j < last; ++j) {
        unsigned size = 1u << j;
        unsigned buddy = (pos ^ size) & ~(size-1);
        uint64_t prev = extra && (mode & 1) ? 16384 + size : NIL;
        uint64_t next = extra && (mode & 2) ? 32768 + size : NIL;
        if (prev != NIL) link_free(j, prev, NIL, buddy);
        link_free(j, buddy, prev, next);
        if (next != NIL) link_free(j, next, buddy, NIL);
    }
    if (extra && (mode & 4)) link_free(last, 49152, NIL, NIL);
    if ((mode & 8) && last < 16 && last > order) {
        link_free(order, 1u << last, NIL, s[HEAD/8 + order]);
        if (block(s, 1u << last)[1] != NIL)
            block(s, block(s, 1u << last)[1])[2] = 1u << last;
    }
    memcpy(reference, arena, sizeof arena);
    r[USED/8] -= 1u << order;
    for (unsigned j = order; j < last; ++j) {
        unsigned buddy = ((pos >> j) ^ 1) << j;
        uint64_t *victim = block(r, buddy);
        if (victim[0] != MARK + j) return 1;
        victim[0] = j;
        if (victim[2] == NIL) r[HEAD/8 + j] = victim[1];
        else block(r, victim[2])[1] = victim[1];
        if (victim[1] != NIL) block(r, victim[1])[2] = victim[2];
    }
    uint64_t old = r[HEAD/8 + last];
    block(r, 0)[0] = MARK + last;
    block(r, 0)[1] = old;
    block(r, 0)[2] = NIL;
    if (old != NIL) block(r, old)[2] = 0;
    r[HEAD/8 + last] = 0;
    const uint64_t slot = 2048 + 8*(mode % 15);
    uint64_t arg = slot;
    s[slot/8] = (MARK * (mode % 3 + 1)) | (uint32_t)(0xf00d0000 + direction);
    r[slot/8] = (uint32_t)s[slot/8];
    s[slot/8+16] = BASE + pos + 16;
    r[slot/8+16] = 0;
    s[1584/8] = mode == 15 ? 65535 : mode + 1;
    r[1584/8] = s[1584/8] - 1;
    if (test_conn_free(s, &arg) || arg != slot || memcmp(arena, reference, sizeof arena)) {
        fprintf(stderr, "release mismatch %u %u %u %u\n", order, last, direction, mode);
        return 1;
    }
    return 0;
}

int main(void) {
    uint64_t arg = 2048;
    memset(arena, 0xa5, sizeof arena);
    s[HEAP/8] = BASE;
    s[SIZE/8] = s[USED/8] = CAP;
    s[arg/8] = MARK | UINT32_MAX;
    s[arg/8+16] = 0;
    memcpy(reference, arena, sizeof arena);
    s[1584/8] = 1;
    r[1584/8] = 0;
    r[arg/8] = UINT32_MAX;
    if (test_conn_free(s, &arg) || arg != 2048 || memcmp(arena, reference, sizeof arena)) return 1;
    const unsigned patterns[] = {0, 0xffff, 0x5555, 0xaaaa};
    unsigned count = 1;
    for (unsigned k = 6; k <= 16; ++k)
        for (unsigned last = k; last <= 16; ++last)
            for (unsigned i = 0; i < 4; ++i)
                for (unsigned mode = 0; mode < 16; ++mode) {
                    if (run(k, last, patterns[i], mode)) return 1;
                    ++count;
                }
    printf("connection release passed %u cases\n", count);
    return 0;
}
