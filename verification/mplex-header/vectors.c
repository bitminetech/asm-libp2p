/* Direct ABI vectors for the two aligned records returned by the Mplex helper. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct record { uint64_t length; uint8_t bytes[16]; };
struct output { struct record key, length; };
extern uint64_t test_mplex_header(const uint64_t input[2], struct output *);

struct vector { uint64_t value; size_t length; uint8_t bytes[10]; };

static const struct vector vectors[] = {
    {0, 1, {0}}, {8, 1, {8}}, {127, 1, {127}}, {128, 2, {128, 1}},
    {300, 2, {172, 2}}, {16383, 2, {255, 127}}, {16384, 3, {128, 128, 1}},
    {1048576, 3, {128, 128, 64}},
    {UINT64_C(0x7ffffffffffffffe), 9, {254,255,255,255,255,255,255,255,127}},
    {UINT64_C(0x8000000000000000), 10, {128,128,128,128,128,128,128,128,128,1}},
    {UINT64_MAX, 10, {255,255,255,255,255,255,255,255,255,1}},
};

static int record_ok(const struct record *record, const struct vector *vector) {
    if (record->length != vector->length ||
        memcmp(record->bytes, vector->bytes, vector->length) != 0) return 0;
    for (size_t i = vector->length; i < sizeof record->bytes; ++i)
        if (record->bytes[i] != 0) return 0;
    return 1;
}

int main(void) {
    const size_t count = sizeof vectors / sizeof vectors[0];
    size_t passed = 0;
    for (size_t key = 0; key < count; ++key) {
        for (size_t length = 0; length < count; ++length) {
            _Alignas(16) uint64_t input[2] = {vectors[key].value, vectors[length].value};
            struct { _Alignas(16) uint8_t before[16]; struct output result; uint8_t after[16]; } guarded;
            uint8_t canary[16];
            memset(&guarded, 0xa5, sizeof guarded);
            memset(canary, 0xa5, sizeof canary);
            if (test_mplex_header(input, &guarded.result) != 0 ||
                input[0] != vectors[key].value || input[1] != vectors[length].value ||
                memcmp(guarded.before, canary, sizeof canary) ||
                memcmp(guarded.after, canary, sizeof canary) ||
                !record_ok(&guarded.result.key, &vectors[key]) ||
                !record_ok(&guarded.result.length, &vectors[length])) {
                fprintf(stderr, "mplex_header vector %zu,%zu failed\n", key, length);
                return 1;
            }
            ++passed;
        }
    }
    printf("mplex_header: %zu vectors passed\n", passed);
    return 0;
}
