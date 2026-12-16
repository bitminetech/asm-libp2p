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

extern uint64_t ASM_ABI test_libp2p_mc_tail(const void *, uint64_t *);
extern void *ASM_ABI test_mc_find(void *, const void *, uint64_t);
extern void ASM_ABI test_mc_drop_tail(void *);
extern uint64_t ASM_ABI test_mc_shift(void *);
extern void ASM_ABI test_mc_put(void *, const void *, uint64_t, uint64_t, uint64_t, uint64_t);

enum {
    MC_OFFSET = 1392, MC_COUNT = 1400, MC_INDEX = 1408, MC_STRIDE = 1416,
    MC_HEAD = 1544, MC_USED = 1552, HEARTBEATS = 1568,
    MCACHE_LEN = 808, ENTRY_USED = 72,
};

static void write_word(unsigned char *state, size_t offset, uint64_t value)
{
    for (size_t i = 0; i < 8; ++i)
        state[offset + i] = (unsigned char)(value >> (8 * i));
}

static uint64_t read_word(const unsigned char *state, size_t offset)
{
    uint64_t word = 0;
    for (size_t i = 0; i < 8; ++i)
        word |= (uint64_t)state[offset + i] << (8 * i);
    return word;
}

static size_t stride_for(size_t peers)
{
    return 80 + 8 * ((peers + 31) / 32);
}

static void initialize(unsigned char *state, size_t extent, size_t entries,
                       size_t count, size_t stride)
{
    write_word(state, 0, extent);
    write_word(state, MC_OFFSET, entries);
    write_word(state, MC_COUNT, count);
    write_word(state, MC_INDEX, entries + count * stride);
    write_word(state, MC_STRIDE, stride);
}

static int direct_vectors(size_t entries, size_t count, size_t stride)
{
    const size_t extent = entries + count * (stride + 8);
    unsigned char *state = calloc(1, extent);
    if (!state)
        return 1;
    initialize(state, extent, entries, count, stride);
    const size_t heads[] = {0, count / 2, count - 1};
    const size_t counts[] = {0, 1, count / 2, count};
    int failed = 0;
    for (size_t hi = 0; !failed && hi < sizeof heads / sizeof heads[0]; ++hi) {
        for (size_t ui = 0; !failed && ui < sizeof counts / sizeof counts[0]; ++ui) {
            const size_t head = heads[hi], used = counts[ui];
            write_word(state, MC_HEAD, head);
            write_word(state, MC_USED, used);
            unsigned char header[2048];
            memcpy(header, state, sizeof header);
            const size_t oldest = used ? (head + count - used) % count : 0;
            uint64_t output[] = {UINT64_MAX, UINT64_MAX, UINT64_MAX, UINT64_MAX};
            uint64_t status = test_libp2p_mc_tail(state, &output[1]);
            const uint64_t offset = used ? entries + stride * oldest : 0;
            failed = status || output[0] != UINT64_MAX || output[3] != UINT64_MAX ||
                output[1] != offset || output[2] != oldest || memcmp(header, state, sizeof header);
            if (failed)
                fprintf(stderr, "mc_tail count=%zu stride=%zu head=%zu used=%zu returned %" PRIu64
                        ",%" PRIu64 " status=%" PRIu64 "\n", count, stride, head, used,
                        output[1], output[2], status);
        }
    }
    free(state);
    return failed;
}

static int caller_vectors(void)
{
    const size_t entries = 4096, count = 3, stride = 96;
    const size_t extent = entries + count * (stride + 8);
    unsigned char *state = calloc(1, extent);
    if (!state)
        return 1;
    initialize(state, extent, entries, count, stride);
    write_word(state, MC_HEAD, 2);
    write_word(state, MCACHE_LEN, 5);
    const unsigned char ids[] = {0x12, 0x34, 0x56};
    for (size_t i = 0; i < sizeof ids; ++i) {
        write_word(state, HEARTBEATS, 7 + i);
        test_mc_put(state, ids + i, 1, 0, 0, 0);
    }
    int failed = read_word(state, MC_USED) != 3 || read_word(state, MC_HEAD) != 2 ||
        test_mc_find(state, ids, 1) != state + entries + 2 * stride;
    test_mc_drop_tail(state);
    failed |= read_word(state, MC_USED) != 2 || test_mc_find(state, ids, 1) != NULL ||
        read_word(state, entries + 2 * stride + ENTRY_USED) != 0;
    write_word(state, HEARTBEATS, 12);
    failed |= test_mc_shift(state) != 0;
    failed |= read_word(state, MC_USED) != 2;
    write_word(state, HEARTBEATS, 13);
    failed |= test_mc_shift(state) != 0;
    failed |= read_word(state, MC_USED) != 1 || test_mc_find(state, ids + 1, 1) != NULL ||
        test_mc_find(state, ids + 2, 1) != state + entries + stride;
    write_word(state, HEARTBEATS, 14);
    failed |= test_mc_shift(state) != 0;
    failed |= test_mc_shift(state) != 0;
    test_mc_drop_tail(state);
    failed |= read_word(state, MC_USED) != 0 || test_mc_find(state, ids + 2, 1) != NULL;
    free(state);
    if (failed)
        fputs("mc_tail caller lifecycle failed\n", stderr);
    return failed;
}

int main(void)
{
    const size_t capacities[] = {1, 2, 8, 31, 257};
    const size_t peers[] = {1, 32, 33, 64, 65, 32768, 65535};
    for (size_t i = 0; i < sizeof capacities / sizeof capacities[0]; ++i)
        for (size_t j = 0; j < sizeof peers / sizeof peers[0]; ++j)
            if (direct_vectors(4096 + 8 * j, capacities[i], stride_for(peers[j])))
                return 1;
    if (direct_vectors(8192, 1048576, stride_for(1)) || caller_vectors())
        return 1;
    puts("mc_tail: pointer ABI ring and caller vectors passed");
    return 0;
}
