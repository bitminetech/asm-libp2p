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

extern uint64_t ASM_ABI test_libp2p_mc_args(const void *, uint64_t *, uint64_t *, uint64_t *, uint64_t *);
extern void *ASM_ABI test_mc_find(void *, const void *, uint64_t);
extern void ASM_ABI test_mc_drop_tail(void *);
extern void ASM_ABI test_mc_put(void *, const void *, uint64_t, uint64_t, uint64_t, uint64_t);
extern uint64_t *ASM_ABI test_emit_gossip(void *, void *, uint64_t);

enum {
    PEER_OFFSET = 1328, PEER_COUNT = 1336, TOPIC_OFFSET = 1344, TOPIC_COUNT = 1352,
    MC_OFFSET = 1392, MC_COUNT = 1400, MC_INDEX = 1408, MC_STRIDE = 1416,
    MC_HEAD = 1544, MC_USED = 1552, HEARTBEATS = 1568,
    MCACHE_GOSSIP = 816, MAX_IHAVE_LENGTH = 872,
    ENTRY_ID = 8, ENTRY_DATA_LEN = 56, ENTRY_WINDOW = 64, ENTRY_USED = 72,
    SCRATCH_BYTES = 608928,
};

static void write_word(unsigned char *state, size_t offset, uint64_t value)
{
    for (size_t i = 0; i < 8; ++i)
        state[offset + i] = (unsigned char)(value >> (8 * i));
}

static uint64_t read_word(const unsigned char *state, size_t offset)
{
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; ++i)
        value |= (uint64_t)state[offset + i] << (8 * i);
    return value;
}

static size_t node_stride(size_t peers)
{
    return 80 + 8 * ((peers + 31) / 32);
}

static int check_callers(unsigned char *state, size_t entries, size_t capacity, size_t stride,
                         unsigned char *scratch)
{
    const unsigned char id[] = {0x12, 0x34, 0x56, 0x78};
    const unsigned char other[] = {0x12, 0x34, 0x56, 0x79};
    const size_t row = entries + (capacity - 1) * stride;
    const size_t next = capacity == 1 ? row : entries;

    if (test_mc_find(state, id, sizeof id))
        return 1;
    write_word(state, MC_HEAD, capacity - 1);
    write_word(state, HEARTBEATS, 9);
    memset(state + row, 0xa5, stride);
    test_mc_put(state, id, sizeof id, 0, 0, 17);
    if (read_word(state, MC_HEAD) || read_word(state, MC_USED) != 1 ||
        read_word(state, row + ENTRY_USED) != 1 || read_word(state, row + ENTRY_WINDOW) != 9 ||
        read_word(state, row + ENTRY_DATA_LEN) != 17 ||
        test_mc_find(state, id, sizeof id) != state + row || test_mc_find(state, other, sizeof other))
        return 1;
    for (size_t i = 80; i < stride; ++i)
        if (state[row + i])
            return 1;

    if (scratch) {
        /* One inactive peer gives gossip a valid topic and no recipient. The
         * collected descriptor still witnesses traversal at the configured stride. */
        write_word(state, PEER_OFFSET, 2008);
        write_word(state, PEER_COUNT, 1);
        write_word(state, TOPIC_OFFSET, 2256);
        write_word(state, TOPIC_COUNT, 1);
        write_word(state, MAX_IHAVE_LENGTH, 16);
        write_word(state, MCACHE_GOSSIP, 1);
        uint64_t *ids = test_emit_gossip(state, scratch, 0);
        if (ids[0] != (uintptr_t)(state + row + ENTRY_ID) || ids[1] != sizeof id)
            return 1;
        ids[0] = ids[1] = 0;
        write_word(state, HEARTBEATS, 10);
        if (test_emit_gossip(state, scratch, 0) != ids || ids[0] || ids[1])
            return 1;
    }

    test_mc_drop_tail(state);
    if (read_word(state, MC_USED) || read_word(state, row + ENTRY_USED) ||
        test_mc_find(state, id, sizeof id))
        return 1;
    test_mc_drop_tail(state);
    test_mc_put(state, other, sizeof other, 0, 0, 29);
    return read_word(state, MC_USED) != 1 ||
           test_mc_find(state, other, sizeof other) != state + next;
}

static int check(size_t entries, size_t capacity, size_t peers, unsigned char *scratch)
{
    const size_t stride = node_stride(peers);
    const size_t index = entries + capacity * stride;
    const size_t extent = index + capacity * 8;
    unsigned char *state = calloc(1, extent);
    unsigned char *before = malloc(extent);
    if (!state || !before) {
        free(state);
        free(before);
        return 1;
    }

    write_word(state, 0, extent);
    write_word(state, MC_OFFSET, entries);
    write_word(state, MC_COUNT, capacity);
    write_word(state, MC_INDEX, index);
    write_word(state, MC_STRIDE, stride);
    state[index - 1] = 0xa5;
    memcpy(before, state, extent);

    uint64_t words[9];
    for (size_t i = 0; i < 9; ++i)
        words[i] = UINT64_MAX;
    const uint64_t status = test_libp2p_mc_args(state, &words[7], &words[1], &words[5], &words[3]);
    int failed = status || words[7] != index || words[1] != 2 * capacity ||
        words[5] != entries || words[3] != stride || words[0] != UINT64_MAX ||
        words[2] != UINT64_MAX || words[4] != UINT64_MAX || words[6] != UINT64_MAX ||
        words[8] != UINT64_MAX || memcmp(state, before, extent) != 0;
    if (!failed)
        failed = check_callers(state, entries, capacity, stride, scratch);
    if (failed)
        fprintf(stderr, "mc_args disagrees at offset %zu, capacity %zu, peer limit %zu: status=%" PRIu64 "\n",
                entries, capacity, peers, status);
    free(before);
    free(state);
    return failed;
}

int main(void)
{
    const size_t capacities[] = {1, 2, 128, 257};
    const size_t offsets[] = {4096, 4104, 8192, 65536};
    const size_t peer_limits[] = {1, 2, 31, 32, 33, 63, 64, 65, 32768, 32769, 65504, 65535};
    unsigned char *scratch = calloc(1, SCRATCH_BYTES);
    if (!scratch)
        return 1;
    for (size_t i = 0; i < sizeof capacities / sizeof capacities[0]; ++i)
        for (size_t j = 0; j < sizeof offsets / sizeof offsets[0]; ++j)
            for (size_t k = 0; k < sizeof peer_limits / sizeof peer_limits[0]; ++k)
                if (check(offsets[j], capacities[i], peer_limits[k], k == 0 ? scratch : NULL)) {
                    free(scratch);
                    return 1;
                }
    free(scratch);

    uint64_t sample = UINT64_C(0x8d265c4017357c13);
    for (size_t i = 0; i < 100; ++i) {
        sample ^= sample << 13;
        sample ^= sample >> 7;
        sample ^= sample << 17;
        if (check(4096 + (size_t)((sample >> 34) % 4096) * 8, (size_t)(sample % 512) + 1,
                  (size_t)((sample >> 10) % 4096) + 1, NULL))
            return 1;
    }
    puts("mc_args: 292 cache stride, layout, caller and frame vectors passed");
    return 0;
}
