/* Direct vectors for the internal fixed-output varint encoder. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct encoded { uint64_t length; uint8_t bytes[16]; };
extern uint64_t test_varint_put(const uint64_t *, struct encoded *);

static int check(uint64_t value, const uint8_t *expected, size_t length) {
    struct { uint64_t before; struct encoded output; uint64_t after; } guarded;
    uint64_t input = value;
    memset(&guarded, 0xa5, sizeof guarded);
    if (test_varint_put(&input, &guarded.output) != 0 || input != value ||
        guarded.before != UINT64_C(0xa5a5a5a5a5a5a5a5) ||
        guarded.after != UINT64_C(0xa5a5a5a5a5a5a5a5) ||
        guarded.output.length != length ||
        memcmp(guarded.output.bytes, expected, length) != 0) return 1;
    for (size_t i = length; i < sizeof guarded.output.bytes; ++i)
        if (guarded.output.bytes[i] != 0) return 1;
    return 0;
}

int main(void) {
    static const struct { uint64_t value; size_t length; uint8_t bytes[10]; } cases[] = {
        {0, 1, {0}}, {127, 1, {127}}, {128, 2, {128, 1}},
        {300, 2, {172, 2}}, {16383, 2, {255, 127}},
        {16384, 3, {128, 128, 1}},
        {UINT64_C(0x7fffffffffffffff), 9, {255,255,255,255,255,255,255,255,127}},
        {UINT64_C(0x8000000000000000), 10, {128,128,128,128,128,128,128,128,128,1}},
        {UINT64_MAX, 10, {255,255,255,255,255,255,255,255,255,1}},
    };
    for (size_t i = 0; i < sizeof cases / sizeof cases[0]; ++i) {
        if (check(cases[i].value, cases[i].bytes, cases[i].length)) {
            fprintf(stderr, "varint_put vector %zu failed\n", i);
            return 1;
        }
    }
    puts("varint_put: 9 vectors passed");
    return 0;
}
