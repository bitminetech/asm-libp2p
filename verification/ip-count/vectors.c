#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_ip_count(const void *, const uint64_t *, uint64_t *);

enum { table = 2040, stride = 184, max_peers = 65535 };
static const uint64_t key[] = {UINT64_C(0x100000005), UINT64_C(0x80000000ffffffff), 6};
static unsigned cases;

static void word(void *at, uint64_t value) {
    memcpy(at, &value, 8);
}

static int check(unsigned char *state, unsigned char *saved, unsigned count, unsigned pattern) {
    uint64_t guard = UINT64_C(0xa5a5ccddeeff1234);
    uint64_t query[] = {guard, key[0], key[1], key[2], guard};
    uint64_t output[] = {guard, UINT64_MAX, guard};
    uint64_t expected = 0;
    size_t extent = table + count * (size_t)stride;
    word(state, extent);
    word(state + 1328, table);
    word(state + 1336, count);
    for (unsigned i = 0; i < count; ++i) {
        unsigned char *row = state + table + i * stride;
        uint32_t phase = 1;
        uint64_t address[] = {key[0], key[1], key[2]};
        unsigned variant = pattern == 8 ? (i * 17 + count * 3) % 8 : pattern;
        if (variant == 1) phase = 0;
        if (variant == 2) phase = 2;
        if (variant == 3) phase |= UINT32_C(0x80000000);
        if (variant >= 4 && variant <= 6) address[variant - 4] ^= UINT64_C(1) << (i % 64);
        if (variant == 7 && i + 1 != count) address[2] = 4;
        memcpy(row + 4, &phase, 4);
        memcpy(row + 96, address, sizeof address);
        expected += phase == 1 && !memcmp(key, address, sizeof key);
    }
    memcpy(saved, state, extent);
    const uint64_t *source = pattern == 0 && count ?
        (const uint64_t *)(state + table + 96) : query + 1;
    uint64_t status = test_ip_count(state, source, output + 1);
    ++cases;
    return status == 0 && output[1] == expected && output[0] == guard && output[2] == guard &&
        query[0] == guard && query[4] == guard && !memcmp(query + 1, key, sizeof key) &&
        !memcmp(state, saved, extent);
}

int main(void) {
    size_t size = table + (size_t)max_peers * stride;
    unsigned char *state = malloc(size), *saved = malloc(size);
    if (!state || !saved) return 1;
    memset(state, 0xa6, size);
    for (unsigned pattern = 0; pattern <= 8; ++pattern) {
        for (unsigned n = 0; n <= 128; ++n)
            if (!check(state, saved, n, pattern)) return 1;
        if (!check(state, saved, max_peers, pattern)) return 1;
    }
    free(saved);
    free(state);
    printf("IP count passed %u cases\n", cases);
    return 0;
}
