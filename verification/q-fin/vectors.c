#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern CORE_ABI uint64_t test_q_fin(uint64_t *, uint64_t *, const uint64_t *);

static unsigned cases;

static int check(unsigned mode, unsigned row, uint64_t kind, uint64_t flags,
                 uint64_t offset, uint64_t count, uint64_t room)
{
    uint64_t state[346], before[346], action[24], result[24];
    const uint64_t guard = UINT64_C(0xd5f83c92118ab512);
    const uint64_t gen = row < 2 ? 42 : UINT32_MAX;
    const unsigned slot = row & 1;
    const uint64_t handle = (gen << 32) | slot;
    const uint32_t key = mode == 1 ? 2 : mode == 2 ? UINT32_MAX : 1-slot;
    const uint64_t id = UINT64_C(0xcafebeef00000000) | key;
    const uint32_t index = mode == 3 ? 2 : mode == 4 ? UINT32_MAX : slot;
    uint64_t input[] = {guard, 24, 8, id, guard};
    uint64_t *p = state+1;
    const unsigned at = 2008/8 + slot*46;
    for (unsigned i = 0; i < 346; ++i) state[i] = guard + i;
    for (unsigned i = 0; i < 24; ++i) action[i] = guard - i;
    p[1312/8] = 2008;
    p[1320/8] = 2;
    p[1488/8] = 2744;
    p[2744/8] = UINT64_MAX;
    if (key < 2) memcpy((unsigned char *)p+2744+4*key, &index, 4);
    p[at] = gen | (mode == 5 ? 0 : UINT64_C(1) << 32);
    p[at+2] = mode == 6 ? id ^ (UINT64_C(1) << 32) : id;
    p[at+3] = flags;
    p[at+4] = kind;
    action[1] = offset + count + room;
    action[2] = offset;
    action[3] = count;
    memcpy(before, state, sizeof before);
    memcpy(result, action, sizeof result);
    const int emit = !mode && !(flags & 64) && kind == 3 && (flags & 128);
    const int status = emit && room < 24;
    if (!mode && !(flags & 64) && !status) {
        before[1+at+3] |= 64;
        if (flags & 16) before[1+at+3] |= 256;
        if (kind <= 1) before[1+at+3] |= 8;
        if (emit) {
            unsigned i = 1 + (offset + count)/8;
            result[3] += 24;
            result[i] = 24;
            result[i+1] = 14;
            result[i+2] = handle;
        }
    }
    ++cases;
    if (test_q_fin(p, action+1, input+1) != (uint64_t)status ||
        memcmp(state, before, sizeof state) || memcmp(action, result, sizeof action) ||
        input[0] != guard || input[1] != 24 || input[2] != 8 || input[3] != id || input[4] != guard) return 0;
    return 1;
}

int main(void)
{
    const uint64_t kinds[] = {0,1,2,3,4,UINT64_C(0x100000003),UINT64_MAX};
    const uint64_t rooms[] = {0,8,16,23,24,25,64};
    for (unsigned mode = 0; mode < 7; ++mode)
    for (unsigned k = 0; k < 7; ++k)
    for (unsigned i = 0; i < 64; ++i)
    for (unsigned r = 0; r < 7; ++r)
    for (unsigned j = 0; j < 4; ++j) {
        uint64_t flags = i*8 + ((j & 1) ? UINT64_C(0xfffffffffffffe07) : 0);
        if (!check(mode, j, kinds[k], flags, j & 2 ? 48 : 24, j*16, rooms[r])) {
            fprintf(stderr, "QUIC FIN failed at %u\n", cases);
            return 1;
        }
    }
    printf("PASS q-fin %u cases\n", cases);
    return cases != 87808;
}
