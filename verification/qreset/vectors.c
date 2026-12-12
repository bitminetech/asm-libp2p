#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

CORE_ABI uint64_t test_qreset(void *events, const uint64_t *stream);

enum { HEADER = 24, RECORD = 32, RESERVE = 4096 };
static const uint64_t marker = UINT64_C(0xc0decafefeedfacf);

static void word(unsigned char *mem, size_t off, uint64_t value)
{
    memcpy(mem + off, &value, sizeof(value));
}

static int check(size_t count, size_t room, uint64_t handle)
{
    _Alignas(8) unsigned char state[8 + HEADER + RESERVE + 8];
    unsigned char oracle[sizeof(state)];
    unsigned char *events = state + 8;
    unsigned char *expected = oracle + 8;
    uint64_t input[] = {marker, handle, marker};
    for (size_t i = 0; i < sizeof(state); ++i)
        state[i] = (unsigned char)(i * 47 + count * 11 + room);
    word(events, 0, HEADER + count + room);
    word(events, 8, HEADER);
    word(events, 16, count);
    memcpy(oracle, state, sizeof(state));

    if (room >= RECORD) {
        const size_t offset = HEADER + count;
        word(expected, 16, count + RECORD);
        word(expected, offset, RECORD);
        word(expected, offset + 8, 6);
        word(expected, offset + 16, handle);
        word(expected, offset + 24, 0);
    }
    const uint64_t status = test_qreset(events, input + 1);
    if (status != (room < RECORD) || memcmp(state, oracle, sizeof(state)) ||
        input[0] != marker || input[1] != handle || input[2] != marker) {
        fprintf(stderr, "qreset count=%zu room=%zu handle=%" PRIu64 "\n",
                count, room, handle);
        return 1;
    }
    return 0;
}

int main(void)
{
    const size_t counts[] = {0, 8, 24, 32, 88, 128, 1024, RESERVE - 64};
    const uint64_t handles[] = {0, 1, UINT32_MAX, UINT64_C(0x100000000),
                               UINT64_C(0x8000000000000000), UINT64_MAX};
    unsigned cases = 0;
    for (size_t i = 0; i < sizeof(counts) / sizeof(counts[0]); ++i)
        for (size_t room = 0; room <= 64; ++room)
            for (size_t h = 0; h < sizeof(handles) / sizeof(handles[0]); ++h) {
                if (check(counts[i], room, handles[h]))
                    return 1;
                ++cases;
            }
    printf("qreset: %u pointer ABI record vectors passed\n", cases);
    return 0;
}
