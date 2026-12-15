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

extern CORE_ABI uint64_t test_conn_send_close(uint64_t *, uint64_t *, const uint64_t *);

static unsigned cases;

static int check(uint64_t neighbor, uint64_t flags, uint64_t offset, uint64_t count, uint64_t room)
{
    uint64_t conn[212], before[212], action[24], result[24];
    const uint64_t guard = UINT64_C(0xd5f83c92118ab512);
    const uint64_t handle = UINT64_C(0xa5a5a5a500000000) + (cases & 0xffff);
    uint64_t input[3] = {guard, handle, guard};
    for (unsigned i = 0; i < 212; ++i) conn[i] = guard + i;
    for (unsigned i = 0; i < 24; ++i) action[i] = guard - i;
    conn[1] = UINT64_C(0x1a5a5a5a5);
    conn[2] = flags;
    conn[5] = neighbor;
    action[1] = offset + count + room;
    action[2] = offset;
    action[3] = count;
    memcpy(before, conn, sizeof before);
    memcpy(result, action, sizeof result);
    const int emit = !(flags & 1024) && room >= 24;
    if (emit) {
        unsigned i = 1 + (offset + count)/8;
        before[2] &= ~UINT64_C(512);
        result[3] += 24;
        result[i] = 24;
        result[i+1] = 5;
        result[i+2] = handle;
    } else {
        before[2] |= 512;
    }
    ++cases;
    if (test_conn_send_close(conn+1, action+1, input+1) != 0 ||
        memcmp(conn, before, sizeof conn) || memcmp(action, result, sizeof action) ||
        input[0] != guard || input[1] != handle || input[2] != guard) return 0;
    return 1;
}

int main(void)
{
    const uint64_t neighbors[] = {0,1,2,3,4,UINT64_C(0x100000003),UINT64_MAX};
    const uint64_t rooms[] = {0,8,16,23,24,25,64};
    for (unsigned k = 0; k < 7; ++k)
    for (unsigned i = 0; i < 64; ++i)
    for (unsigned r = 0; r < 7; ++r)
    for (unsigned j = 0; j < 4; ++j) {
        uint64_t flags = i*32 + ((j & 1) ? UINT64_C(0xfffffffffffff81f) : 0);
        if (!check(neighbors[k], flags, j & 2 ? 48 : 24, j*16, rooms[r])) {
            fprintf(stderr, "CLOSE failed at %u\n", cases);
            return 1;
        }
    }
    printf("PASS conn-send-close %u cases\n", cases);
    return cases != 12544;
}
