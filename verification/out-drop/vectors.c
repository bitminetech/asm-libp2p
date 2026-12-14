#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

CORE_ABI uint64_t test_out_drop(const uint64_t *limit, void *output);

enum { CAPACITY = 768 };

struct GuardedBytes {
    uint64_t before;
    uint64_t length;
    unsigned char bytes[CAPACITY];
    uint64_t after;
};

static int check(uint64_t length, uint64_t drop, unsigned pattern)
{
    const uint64_t guard = UINT64_C(0xc0decafefeedfacf);
    uint64_t input[] = {guard, drop, guard};
    struct GuardedBytes state = {guard, length, {0}, ~guard};
    for (size_t i = 0; i < CAPACITY; ++i)
        state.bytes[i] = (unsigned char)((i * 71) ^ (i / 16 + length * 11 + pattern));
    struct GuardedBytes expected = state;
    const int invalid = length > CAPACITY || drop > length;
    if (!invalid) {
        expected.length -= drop;
        memmove(expected.bytes, expected.bytes + drop, expected.length);
    }

    const uint64_t status = test_out_drop(input + 1, &state.length);
    if (status != (uint64_t)invalid || input[0] != guard || input[1] != drop ||
        input[2] != guard || memcmp(&expected, &state, sizeof(state)) != 0) {
        fprintf(stderr, "out_drop length=%" PRIu64 " count=%" PRIu64
                " pattern=%u status=%" PRIu64 "\n", length, drop, pattern, status);
        return 1;
    }
    return 0;
}

int main(void)
{
    size_t cases = 0;
    for (uint64_t length = 0; length <= CAPACITY; ++length) {
        for (uint64_t count = 0; count <= length + 1; ++count) {
            if (check(length, count, (unsigned)(length + count)))
                return 1;
            ++cases;
        }
        if (check(length, UINT64_MAX, 1))
            return 1;
        ++cases;
    }
    const uint64_t invalid[] = {CAPACITY + 1, CAPACITY + 8, UINT64_MAX};
    for (size_t i = 0; i < sizeof(invalid) / sizeof(invalid[0]); ++i) {
        for (size_t j = 0; j < sizeof(invalid) / sizeof(invalid[0]); ++j)
            if (check(invalid[i], invalid[j], 0))
                return 1;
        if (check(invalid[i], 0, 0))
            return 1;
        cases += sizeof(invalid) / sizeof(invalid[0]) + 1;
    }
    printf("out_drop: %zu bounded suffix and rejection vectors passed\n", cases);
    return 0;
}
