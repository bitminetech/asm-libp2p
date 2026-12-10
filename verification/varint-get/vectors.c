#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct extents { uint64_t staged, original; };
struct result { uint64_t value, bytes; };

extern uint64_t test_varint_get(const uint8_t *, const struct extents *, struct result *);

static unsigned tests;

static int check(const uint8_t *input, uint64_t original, uint64_t value, uint64_t bytes) {
    const struct extents extent = {original < 10 ? original : 10, original};
    _Alignas(16) uint8_t prefix[16];
    struct { uint64_t before; struct result result; uint64_t after; } guarded = {
        UINT64_C(0x1020304050607080), {UINT64_MAX, UINT64_MAX}, UINT64_C(0x8877665544332211)
    };
    uint8_t saved[sizeof prefix];
    memset(prefix, 0xa5, sizeof prefix);
    memcpy(prefix, input, extent.staged);
    memcpy(saved, prefix, sizeof saved);
    ++tests;
    if (test_varint_get(prefix, &extent, &guarded.result) != 0 ||
            memcmp(prefix, saved, sizeof saved) != 0 ||
            guarded.before != UINT64_C(0x1020304050607080) ||
            guarded.after != UINT64_C(0x8877665544332211) ||
            guarded.result.value != value || guarded.result.bytes != bytes) {
        fprintf(stderr, "varint_get vector %u failed (extent %llu)\n", tests,
                (unsigned long long)original);
        return 0;
    }
    return 1;
}

int main(void) {
    uint8_t prefix[10];
    memset(prefix, 0xff, sizeof prefix);
    for (unsigned n = 0; n < 10; ++n) {
        if (!check(prefix, n, 0, 0))
            return 1;
    }
    for (unsigned byte = 0; byte < 256; ++byte) {
        prefix[9] = (uint8_t)byte;
        uint64_t exact = byte == 0 ? 10 : (byte == 128 || byte == 129 ? 0 : UINT64_MAX);
        uint64_t longer = byte == 0 ? 10 : UINT64_MAX;
        uint64_t value = byte == 0 ? INT64_MAX : 0;
        if (!check(prefix, 10, value, exact) || !check(prefix, 11, value, longer) ||
                !check(prefix, UINT64_MAX, value, longer))
            return 1;
    }
    for (unsigned n = 0; n < 9; ++n) {
        memset(prefix, 0x80, sizeof prefix);
        prefix[n] = 127;
        const uint64_t value = UINT64_C(127) << (7 * n);
        if (!check(prefix, n + 1, value, n + 1) || !check(prefix, 10, value, n + 1))
            return 1;
        prefix[n] = 0;
        if (!check(prefix, 10, 0, n + 1))
            return 1;
    }
    printf("varint_get: %u vectors passed\n", tests);
    return 0;
}
