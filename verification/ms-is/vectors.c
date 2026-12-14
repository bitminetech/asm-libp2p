#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern unsigned test_ms_is(const void *, const unsigned char *, const uint64_t *, uint64_t *);

enum { BUFFER_BYTES = 136, MAX_COMPARED = 128 };

struct record {
    uint64_t state;
    uint64_t held;
    uint64_t header;
    _Alignas(8) unsigned char buffer[BUFFER_BYTES];
};

struct result_frame {
    uint64_t before;
    uint64_t value;
    uint64_t after;
};

static int vector(uint64_t held, uint64_t header, uint64_t count, size_t change) {
    struct record input = {UINT64_C(0x0102938475665748), held, header, {0}};
    struct record original;
    _Alignas(8) unsigned char expected[MAX_COMPARED];
    unsigned char original_expected[MAX_COMPARED];
    uint64_t length = count;
    struct result_frame result = {UINT64_C(0x74cdd81d13b4d342), UINT64_MAX,
                                  UINT64_C(0x31a6cdc8954ef98e)};
    for (size_t i = 0; i < sizeof(input.buffer); ++i)
        input.buffer[i] = (unsigned char)(13 + 43 * i);
    if (held != 0 && held <= sizeof(input.buffer))
        input.buffer[held - 1] = '\n';
    for (size_t i = 0; i < sizeof(expected); ++i)
        expected[i] = (unsigned char)(81 + 39 * i);

    int valid = header <= held && held <= sizeof(input.buffer) &&
                count <= sizeof(expected) && count == held - header;
    if (valid)
        memcpy(expected, input.buffer + header, (size_t)count);
    if (change < count && change < sizeof(expected))
        expected[change] ^= 1;
    uint64_t match = valid &&
                     memcmp(input.buffer + header, expected, (size_t)count) == 0;
    memcpy(&original, &input, sizeof(input));
    memcpy(original_expected, expected, sizeof(expected));

    unsigned status = test_ms_is(&input, expected, &length, &result.value);
    if (status || result.value != match || length != count ||
        result.before != UINT64_C(0x74cdd81d13b4d342) ||
        result.after != UINT64_C(0x31a6cdc8954ef98e) ||
        memcmp(&original, &input, sizeof(input)) ||
        memcmp(original_expected, expected, sizeof(expected))) {
        fprintf(stderr, "ms-is mismatch for held=%llu header=%llu count=%llu change=%zu\n",
                (unsigned long long)held, (unsigned long long)header,
                (unsigned long long)count, change);
        return 1;
    }
    return 0;
}

int main(void) {
    static const uint64_t boundaries[] = {0, 1, 2, 8, 127, 128, 129, 135, 136,
                                          137, UINT64_C(1) << 63, UINT64_MAX - 1,
                                          UINT64_MAX};
    const size_t boundary_count = sizeof(boundaries) / sizeof(boundaries[0]);
    unsigned cases = 0;
    for (size_t left = 0; left < boundary_count; ++left)
        for (size_t head = 0; head < boundary_count; ++head)
            for (size_t n = 0; n < boundary_count; ++n) {
                if (vector(boundaries[left], boundaries[head], boundaries[n], SIZE_MAX))
                    return 1;
                ++cases;
            }
    for (size_t length = 0; length <= MAX_COMPARED; ++length) {
        size_t header = BUFFER_BYTES - length;
        for (size_t change = 0; change <= length; ++change) {
            if (vector(BUFFER_BYTES, header, length, change))
                return 1;
            ++cases;
        }
    }
    printf("ms-is: %u aligned negotiation byte comparison vectors passed\n", cases);
    return 0;
}
