#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_stream_reset(void *, const uint64_t *);

enum { BASE = 4096, CAP = 65536, HEAP = 1464, SIZE = 1472, HEAD = 1592, USED = 1976, SLOT = 2048, FLAGS = SLOT+24, FIRST = SLOT+88, LAST = SLOT+96, BYTES = SLOT+104 };
#define NIL UINT64_MAX
#define MARK (UINT64_C(1) << 32)

static uint64_t arena[(BASE+CAP)/8+2], reference[(BASE+CAP)/8+2];
static uint64_t *const s = arena+1;
static uint64_t *const r = reference+1;

static int reset(void) {
    uint64_t request = SLOT;
    return test_stream_reset(s, &request) || request != SLOT;
}

static void expected_reset(void) {
    r[FIRST/8] = r[LAST/8] = NIL;
    r[BYTES/8] = 0;
    r[FLAGS/8] = (r[FLAGS/8] | 32) & ~UINT64_C(128);
}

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
    s[FIRST/8] = BASE + pos + 16;
    s[LAST/8] = s[FIRST/8];
    s[FLAGS/8] = ((uint64_t)direction << 32) | ((mode & 1) ? 32 : 0) | ((mode & 2) ? 128 : 0);
    s[BYTES/8] = (1u << order)-32;
    block(s, pos)[2] = NIL;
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
    expected_reset();
    if (reset() || memcmp(arena, reference, sizeof arena)) {
        fprintf(stderr, "release mismatch %u %u %u %u\n", order, last, direction, mode);
        return 1;
    }
    return 0;
}

/* Release all allocations of one order. Vary the traversal order to
 * exercise reuse of the old head and the fully coalesced final block. */
static int chain(unsigned k, unsigned mask) {
    const unsigned size = 1u << k, n = CAP/size;
    memset(arena, 0x5a, sizeof arena);
    s[HEAP/8] = BASE;
    s[SIZE/8] = s[USED/8] = CAP;
    for (unsigned i = 0; i < 48; ++i) s[HEAD/8+i] = NIL;
    s[FIRST/8] = s[LAST/8] = NIL;
    for (unsigned i = n; i != 0; --i) {
        unsigned pos = ((i-1) ^ (mask & (n-1))) * size;
        block(s, pos)[0] = k;
        block(s, pos)[2] = s[FIRST/8];
        if (i == n) s[LAST/8] = BASE + pos + 16;
        s[FIRST/8] = BASE + pos + 16;
    }
    s[BYTES/8] = n * (size-32);
    s[FLAGS/8] = UINT64_MAX;
    if (reset() || s[USED/8] || s[FIRST/8] != NIL || s[LAST/8] != NIL ||
        s[BYTES/8] || s[FLAGS/8] != (UINT64_MAX-128) || s[HEAD/8+16] ||
        block(s,0)[0] != MARK+16 || block(s,0)[1] != NIL || block(s,0)[2] != NIL) return 1;
    for (unsigned i = 0; i < 48; ++i) if (i != 16 && s[HEAD/8+i] != NIL) return 1;
    memcpy(reference, arena, sizeof arena);
    return reset() || memcmp(arena, reference, sizeof arena);
}

int main(void) {
    memset(arena, 0xa5, sizeof arena);
    s[HEAP/8] = BASE;
    s[SIZE/8] = s[USED/8] = CAP;
    s[BYTES/8] = 0;
    s[FIRST/8] = s[LAST/8] = NIL;
    memcpy(reference, arena, sizeof arena);
    expected_reset();
    if (reset() || memcmp(arena, reference, sizeof arena)) return 1;
    const unsigned patterns[] = {0, 0xffff, 0x5555, 0xaaaa};
    unsigned count = 1;
    for (unsigned k = 6; k <= 16; ++k)
        for (unsigned last = k; last <= 16; ++last)
            for (unsigned i = 0; i < 4; ++i)
                for (unsigned mode = 0; mode < 16; ++mode) {
                    if (run(k, last, patterns[i], mode)) return 1;
                    ++count;
                }
    for (unsigned k = 6; k <= 16; ++k)
        for (unsigned d = 0; d < 4; ++d) {
            if (chain(k, patterns[d])) return 1;
            ++count;
        }
    printf("stream reset passed %u cases\n", count);
    return 0;
}
