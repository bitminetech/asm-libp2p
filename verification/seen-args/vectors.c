#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_libp2p_seen_args(const void *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);

extern void *ASM_ABI test_seen_find(void *, const void *, uint64_t);
extern void ASM_ABI test_seen_drop_tail(void *);

static void write_word(unsigned char *state, size_t offset, uint64_t value)
{
    for (size_t i = 0; i < 8; ++i)
        state[offset + i] = (unsigned char)(value >> (8 * i));
}

static int check_callers(unsigned char *state, size_t entries, size_t index, size_t capacity)
{
    const unsigned char id[] = {0x12, 0x34, 0x56, 0x78};
    const unsigned char other[] = {0x12, 0x34, 0x56, 0x79};
    uint64_t hash = UINT64_C(0xcbf29ce484222325);
    for (size_t i = 0; i < sizeof id; ++i)
        hash = (hash ^ id[i]) * UINT64_C(0x100000001b3);

    const size_t tail = capacity - 1;
    const size_t row = entries + tail * 96;
    const size_t bucket = index + (size_t)(hash % (2 * capacity)) * 4;
    if (test_seen_find(state, id, sizeof id) || state[1536] != 0)
        return 1;

    write_word(state, 1528, 0);
    write_word(state, 1536, 1);
    write_word(state, row, sizeof id);
    memcpy(state + row + 8, id, sizeof id);
    for (size_t i = 0; i < 4; ++i)
        state[bucket + i] = (unsigned char)(capacity >> (8 * i));
    if (test_seen_find(state, id, sizeof id) != state + row ||
        test_seen_find(state, other, sizeof other))
        return 1;

    test_seen_drop_tail(state);
    const unsigned char empty[8] = {0};
    if (memcmp(state + 1536, empty, 8) || memcmp(state + bucket, empty, 4) ||
        test_seen_find(state, id, sizeof id))
        return 1;
    test_seen_drop_tail(state);
    return memcmp(state + 1536, empty, 8) != 0;
}

static int check(size_t entries, size_t capacity)
{
    const size_t index = entries + capacity * 96;
    const size_t extent = index + capacity * 8;
    unsigned char *state = calloc(1, extent);
    if (!state)
        return 1;

    write_word(state, 0, extent);
    write_word(state, 1368, entries);
    write_word(state, 1376, capacity);
    write_word(state, 1384, index);
    state[index - 1] = 0xa5;

    unsigned char *before = malloc(extent);
    if (!before) {
        free(state);
        return 1;
    }
    memcpy(before, state, extent);

    const uint64_t sentinel = UINT64_MAX;
    uint64_t words[9];
    for (size_t i = 0; i < 9; ++i)
        words[i] = sentinel;

    uint64_t result = test_libp2p_seen_args(state, &words[7], &words[1], &words[5], &words[3]);
    const int failed = result || words[7] != index || words[1] != 2 * capacity ||
        words[5] != entries || words[3] != 96 || words[0] != sentinel ||
        words[2] != sentinel || words[4] != sentinel || words[6] != sentinel ||
        words[8] != sentinel || memcmp(state, before, extent) != 0 ||
        check_callers(state, entries, index, capacity);
    free(before);
    free(state);
    if (failed)
        fprintf(stderr, "seen_args disagrees at offset %zu, capacity %zu: status=%" PRIu64 "\n",
                entries, capacity, result);
    return failed;
}

int main(void)
{
    const size_t capacities[] = {1, 2, 3, 127, 128, 255, 256, 257, 32767, 32768, 65535, 65536};
    const size_t offsets[] = {2008, 2016, 4096, 65536};
    for (size_t i = 0; i < sizeof capacities / sizeof capacities[0]; ++i)
        for (size_t j = 0; j < sizeof offsets / sizeof offsets[0]; ++j)
            if (check(offsets[j], capacities[i]))
                return 1;

    uint64_t sample = UINT64_C(0x56e3af21ae61bcb3);
    for (size_t i = 0; i < 244; ++i) {
        sample ^= sample << 13;
        sample ^= sample >> 7;
        sample ^= sample << 17;
        if (check(2008 + (size_t)((sample >> 30) % 4096) * 8, (size_t)(sample % 1024) + 1))
            return 1;
    }
    puts("seen_args: 292 cache layout, output and frame vectors passed");
    return 0;
}
