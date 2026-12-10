#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern uint64_t libp2p_yamux_header(const uint64_t *, const uint64_t *,
                                    const uint64_t *, const uint64_t *, void *);

static uint64_t next(uint64_t *state) {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    return *state;
}

static int check(uint64_t type, uint64_t flags, uint64_t id, uint64_t length) {
    uint64_t output[3] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};
    const uint8_t expected[12] = {0, type, flags >> 8, flags,
        id >> 24, id >> 16, id >> 8, id,
        length >> 24, length >> 16, length >> 8, length};
    return libp2p_yamux_header(&type, &flags, &id, &length, output) == 0 &&
        memcmp(output, expected, sizeof expected) == 0 &&
        ((uint8_t *)output)[12] == 255;
}

int main(void) {
    uint64_t seed = UINT64_C(0x9e3779b97f4a7c15);
    if (!check(0, 0, 0, 0) || !check(UINT64_MAX, UINT64_MAX, UINT64_MAX, UINT64_MAX))
        return 1;
    for (unsigned i = 0; i < 100000; i++) {
        uint64_t type = next(&seed), flags = next(&seed);
        uint64_t id = next(&seed), length = next(&seed);
        if (!check(type, flags, id, length)) return 1;
    }
    puts("Yamux header: 100002 cases passed");
    return 0;
}
