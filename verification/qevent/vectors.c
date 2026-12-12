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

CORE_ABI uint64_t test_qevent(void *events, const uint64_t request[2], uint64_t *result);

enum { HEADER = 24, DATA = 262144 };
static const uint64_t marker = UINT64_C(0xc0decafefeedfacf);

static void word(unsigned char *mem, size_t off, uint64_t value)
{
    memcpy(mem + off, &value, sizeof(value));
}

static int check(unsigned char *allocation, unsigned char *oracle, size_t reserve,
                 size_t capacity, size_t count, uint64_t size, uint64_t kind)
{
    const size_t extent = HEADER + reserve + 16;
    unsigned char *events = allocation + 8;
    unsigned char *expected = oracle + 8;
    uint64_t query[] = {marker, kind, size, marker};
    uint64_t result[] = {marker, marker, marker};
    for (size_t i = 0; i < extent; ++i)
        allocation[i] = (unsigned char)(i * 47 + kind * 33 + count);
    word(events, 0, HEADER + capacity);
    word(events, 8, HEADER);
    word(events, 16, count);
    memcpy(oracle, allocation, extent);

    const uint64_t fits = size <= capacity - count;
    if (fits) {
        const size_t offset = HEADER + count;
        word(expected, 16, count + size);
        word(expected, offset, size);
        word(expected, offset + 8, kind);
        word(expected, offset + size - 8, 0);
    }
    const uint64_t status = test_qevent(events, query + 1, result + 1);
    if (status != !fits || result[1] != (fits ? HEADER + count : marker) ||
        query[0] != marker || query[1] != kind || query[2] != size || query[3] != marker ||
        result[0] != marker || result[2] != marker || memcmp(allocation, oracle, extent)) {
        fprintf(stderr, "qevent cap=%zu count=%zu size=%" PRIu64 " kind=%" PRIu64 "\n",
                capacity, count, size, kind);
        return 1;
    }
    return 0;
}

int main(void)
{
    unsigned char *state = malloc(HEADER + DATA + 16);
    unsigned char *oracle = malloc(HEADER + DATA + 16);
    if (!state || !oracle) {
        free(state);
        free(oracle);
        return 1;
    }
    uint64_t cases = 0;
    for (uint64_t kind = 1; kind <= 7; ++kind)
        for (size_t count = 0; count <= 128; count += 8)
            for (size_t size = 24; size <= 128; size += 8)
                for (size_t room = 0; room <= 136; ++room) {
                    if (check(state, oracle, 264, count + room, count, size, kind))
                        return 1;
                    ++cases;
                }
    if (check(state, oracle, DATA, DATA, 0, DATA, 1) ||
        check(state, oracle, DATA, DATA, DATA - 24, 24, 5) ||
        check(state, oracle, DATA, DATA, DATA - 24, 32, 6) ||
        check(state, oracle, DATA, DATA, DATA, 24, 5) ||
        check(state, oracle, DATA, DATA, 0, UINT64_MAX - 7, 4))
        return 1;
    free(state);
    free(oracle);
    printf("qevent: %" PRIu64 " pointer ABI reservation vectors passed\n", cases + 5);
    return 0;
}
