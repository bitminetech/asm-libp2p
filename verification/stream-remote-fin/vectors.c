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

extern CORE_ABI uint64_t test_stream_remote_fin(uint64_t *, uint64_t *, const uint64_t *);

static unsigned cases;

static int check(uint64_t kind, uint64_t flags, uint64_t offset, uint64_t count, uint64_t room)
{
    uint64_t stream[48], before[48], action[24], result[24];
    const uint64_t guard = UINT64_C(0xd5f83c92118ab512);
    const uint64_t handle = UINT64_C(0xa5a5a5a500000000) + (cases & 0xffff);
    uint64_t input[3] = {guard, handle, guard};
    for (unsigned i = 0; i < 48; ++i) stream[i] = guard + i;
    for (unsigned i = 0; i < 24; ++i) action[i] = guard - i;
    stream[1] = UINT64_C(0x1a5a5a5a5);
    stream[4] = flags;
    stream[5] = kind;
    action[1] = offset + count + room;
    action[2] = offset;
    action[3] = count;
    memcpy(before, stream, sizeof before);
    memcpy(result, action, sizeof result);
    const int emit = !(flags & 64) && kind == 3 && (flags & 128);
    const int status = emit && room < 24;
    if (!(flags & 64) && !status) {
        before[4] |= 64;
        if (flags & 16) before[4] |= 256;
        if (kind <= 1) before[4] |= 8;
        if (emit) {
            unsigned i = 1 + (offset + count)/8;
            result[3] += 24;
            result[i] = 24;
            result[i+1] = 14;
            result[i+2] = handle;
        }
    }
    ++cases;
    if (test_stream_remote_fin(stream+1, action+1, input+1) != (uint64_t)status ||
        memcmp(stream, before, sizeof stream) || memcmp(action, result, sizeof action) ||
        input[0] != guard || input[1] != handle || input[2] != guard) return 0;
    return 1;
}

int main(void)
{
    const uint64_t kinds[] = {0,1,2,3,4,UINT64_C(0x100000003),UINT64_MAX};
    const uint64_t rooms[] = {0,8,16,23,24,25,64};
    for (unsigned k = 0; k < 7; ++k)
    for (unsigned i = 0; i < 64; ++i)
    for (unsigned r = 0; r < 7; ++r)
    for (unsigned j = 0; j < 4; ++j) {
        uint64_t flags = i*8 + ((j & 1) ? UINT64_C(0xfffffffffffffe07) : 0);
        if (!check(kinds[k], flags, j & 2 ? 48 : 24, j*16, rooms[r])) {
            fprintf(stderr, "remote FIN failed at %u\n", cases);
            return 1;
        }
    }
    printf("PASS stream-remote-fin %u cases\n", cases);
    return cases != 12544;
}
