#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct record { uint64_t length; uint8_t bytes[16]; };
struct output { struct record key, value; };
extern uint64_t test_pb_varint(const uint64_t input[2], struct output *);

static struct record encode(uint64_t n) {
    struct record result = {0};
    while (n >= 128) {
        result.bytes[result.length++] = (uint8_t)((n % 128) + 128);
        n /= 128;
    }
    result.bytes[result.length++] = (uint8_t)n;
    return result;
}

static int test(uint64_t field, uint64_t value) {
    uint64_t encoded_key = field * 8;
    _Alignas(16) uint64_t input[2] = {encoded_key, value};
    struct { _Alignas(16) uint8_t before[16]; struct output result; uint8_t after[16]; } guarded;
    const struct record expected_key = encode(encoded_key);
    const struct record expected_value = encode(value);
    uint8_t canary[16];
    memset(&guarded, 0xa5, sizeof guarded);
    memset(canary, 0xa5, sizeof canary);
    return test_pb_varint(input, &guarded.result) == 0 &&
        input[0] == encoded_key && input[1] == value &&
        !memcmp(guarded.before, canary, sizeof canary) &&
        !memcmp(guarded.after, canary, sizeof canary) &&
        guarded.result.key.length == expected_key.length &&
        guarded.result.value.length == expected_value.length &&
        !memcmp(guarded.result.key.bytes, expected_key.bytes, sizeof expected_key.bytes) &&
        !memcmp(guarded.result.value.bytes, expected_value.bytes, sizeof expected_value.bytes);
}

int main(void) {
    static const uint64_t fields[] = {
        0, 1, 15, 16, 2047, 2048, UINT64_C(536870911), UINT64_C(536870912),
        (UINT64_C(1) << 60) - 1, UINT64_C(1) << 60,
        (UINT64_C(1) << 61) - 1, UINT64_C(1) << 61,
        (UINT64_C(1) << 61) + 1, UINT64_MAX,
    };
    uint64_t values[20] = {0, UINT64_MAX};
    for (unsigned group = 1; group <= 9; ++group) {
        uint64_t boundary = UINT64_C(1) << (7 * group);
        values[2 * group] = boundary - 1;
        values[2 * group + 1] = boundary;
    }
    size_t count = 0;
    for (size_t f = 0; f < sizeof fields / sizeof fields[0]; ++f) {
        for (size_t v = 0; v < sizeof values / sizeof values[0]; ++v) {
            if (!test(fields[f], values[v])) {
                fprintf(stderr, "pb_varint vector %zu,%zu failed\n", f, v);
                return 1;
            }
            ++count;
        }
    }
    printf("pb_varint: %zu vectors passed\n", count);
    return 0;
}
