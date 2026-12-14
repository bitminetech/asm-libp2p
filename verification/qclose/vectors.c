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

CORE_ABI uint64_t test_qclose(void *events, const uint64_t *conn);

enum { HEADER = 24, DATA = 262144, CLOSE_SIZE = 32, CLOSE_KIND = 7 };
static const uint64_t guard = UINT64_C(0xc0decafefeedfacf);

static void word(unsigned char *mem, size_t off, uint64_t value)
{
    for (size_t i = 0; i < 8; ++i)
        mem[off + i] = (unsigned char)(value >> (8 * i));
}

static int check(unsigned char *allocation, unsigned char *oracle, size_t capacity,
                 size_t count, uint64_t conn)
{
    const size_t extent = HEADER + capacity + 16;
    unsigned char *events = allocation + 8;
    unsigned char *expected = oracle + 8;
    uint64_t input[] = {guard, conn, guard};
    for (size_t i = 0; i < extent; ++i)
        allocation[i] = (unsigned char)(i * 47 + count);
    word(events, 0, HEADER + capacity);
    word(events, 8, HEADER);
    word(events, 16, count);
    memcpy(oracle, allocation, extent);

    /* Exercise repeated success and retry after the first rejected append. */
    for (size_t attempt = 0; attempt < 3; ++attempt) {
        const int fits = capacity - count >= CLOSE_SIZE;
        if (fits) {
            const size_t off = HEADER + count;
            count += CLOSE_SIZE;
            word(expected, 16, count);
            word(expected, off, CLOSE_SIZE);
            word(expected, off + 8, CLOSE_KIND);
            word(expected, off + 16, conn);
            word(expected, off + 24, 0);
        }
        const uint64_t status = test_qclose(events, input + 1);
        if (status != (uint64_t)!fits || input[0] != guard || input[1] != conn ||
            input[2] != guard || memcmp(allocation, oracle, extent) != 0) {
            fprintf(stderr, "qclose cap=%zu count=%zu conn=%" PRIx64 " attempt=%zu\n",
                    capacity, count, conn, attempt);
            return 1;
        }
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

    static const uint64_t handles[] = {0, 1, UINT64_MAX, UINT64_C(0x0123456789abcdef)};
    int failure = 0;
    size_t cases = 0;
    for (size_t i = 0; i < sizeof(handles) / sizeof(handles[0]); ++i)
        for (size_t count = 0; count <= 128; count += 8)
            for (size_t room = 0; room <= 100; ++room) {
                failure |= check(state, oracle, count + room, count, handles[i]);
                ++cases;
            }
    failure |= check(state, oracle, DATA, DATA, UINT64_MAX);
    failure |= check(state, oracle, DATA, DATA - 32, UINT64_MAX);
    failure |= check(state, oracle, DATA, DATA - 64, UINT64_MAX);
    free(state);
    free(oracle);
    if (failure)
        return 1;
    printf("qclose: %zu aligned-buffer capacity and CLOSE record vectors passed\n",
           3 * (cases + 3));
    return 0;
}
