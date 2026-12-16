#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif

extern uint64_t CORE test_libp2p_seen_tail(const void *, uint64_t *);
extern uint64_t CORE test_seen_expire(void *, uint64_t *, const void *, void *);
extern void *CORE test_seen_add(void *, void *, const void *, uint64_t, uint64_t, uint64_t);

enum {
    ENTRIES = 1368, CAPACITY = 1376, INDEX = 1384,
    HEAD = 1528, USED = 1536, TTL = 824,
    NOW = 16, ENTRY_SIZE = 96, HEADER_SIZE = 2008
};

static void put(unsigned char *bytes, size_t off, uint64_t value)
{
    for (unsigned i = 0; i < 8; ++i)
        bytes[off + i] = (unsigned char)(value >> (8 * i));
}

static uint64_t get(const unsigned char *bytes, size_t off)
{
    uint64_t value = 0;
    for (unsigned i = 0; i < 8; ++i)
        value |= (uint64_t)bytes[off + i] << (8 * i);
    return value;
}

static size_t setup(unsigned char *state, size_t start, size_t count)
{
    const size_t extent = start + count * (ENTRY_SIZE + 8);
    memset(state, 0, extent);
    put(state, 0, extent);
    put(state, ENTRIES, start);
    put(state, CAPACITY, count);
    put(state, INDEX, start + count * ENTRY_SIZE);
    return extent;
}

static int direct(unsigned char *state, unsigned char *snapshot, size_t start,
                  size_t count, size_t head, size_t used)
{
    const size_t extent = setup(state, start, count);
    put(state, HEAD, head);
    put(state, USED, used);
    memcpy(snapshot, state, extent);
    uint64_t output[] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};
    const uint64_t expected = used ? start + ((head + count - used) % count) * ENTRY_SIZE : 0;
    return test_libp2p_seen_tail(state, &output[1]) || output[1] != expected ||
           output[0] != UINT64_MAX || output[2] != UINT64_MAX ||
           memcmp(state, snapshot, extent);
}

static uint64_t expire(unsigned char *state, const unsigned char *scratch)
{
    const uint64_t capacity = get(state, CAPACITY);
    uint64_t request[] = {2 * capacity, 0, ENTRY_SIZE, get(state, HEAD),
                          capacity, get(scratch, NOW), get(state, TTL)};
    return test_seen_expire(state + get(state, INDEX), request,
                            state + get(state, ENTRIES), state + USED);
}

static int expiry(unsigned char *state)
{
    const size_t start = HEADER_SIZE;
    const size_t count = 3;
    _Alignas(8) unsigned char scratch[NOW + 8] = {0};
    setup(state, start, count);
    put(state, TTL, 10);
    if (expire(state, scratch) || get(state, USED))
        return 1;

    /* Insert four messages into three slots. The first is overwritten and
       the oldest live slot is the one containing the second message. */
    for (unsigned char id = 1; id <= 4; ++id) {
        put(scratch, NOW, 10 * id);
        if (test_seen_add(state, scratch, &id, 1, 0, 1) !=
            state + start + ((id - 1) % count) * ENTRY_SIZE)
            return 1;
    }
    const uint64_t times[] = {29, 30, 49, 50};
    const uint64_t remaining[] = {3, 2, 1, 0};
    for (size_t i = 0; i < sizeof times / sizeof *times; ++i) {
        put(scratch, NOW, times[i]);
        if (expire(state, scratch) || get(state, USED) != remaining[i] || get(state, HEAD) != 1)
            return 1;
    }

    unsigned char next = 5;
    put(scratch, NOW, 51);
    if (test_seen_add(state, scratch, &next, 1, 0, 1) != state + start + ENTRY_SIZE)
        return 1;
    uint64_t offset = 0;
    return test_libp2p_seen_tail(state, &offset) || offset != start + ENTRY_SIZE;
}

int main(void)
{
    const size_t maximum = 65537;
    const size_t start = 2048;
    const size_t bytes = start + maximum * (ENTRY_SIZE + 8);
    unsigned char *state = malloc(bytes);
    unsigned char *snapshot = malloc(bytes);
    if (!state || !snapshot) {
        free(state);
        free(snapshot);
        return 1;
    }
    size_t checked = 0;
    for (size_t count = 1; count <= 16; ++count)
        for (size_t head = 0; head < count; ++head)
            for (size_t used = 0; used <= count; ++used, ++checked)
                if (direct(state, snapshot, HEADER_SIZE + 8 * (head % 5), count, head, used)) {
                    fprintf(stderr, "ring failure: %zu %zu %zu\n", count, head, used);
                    free(state);
                    free(snapshot);
                    return 1;
                }
    const size_t heads[] = {0, 1, 32768, 65536};
    const size_t used[] = {0, 1, 32768, 65536, 65537};
    for (size_t i = 0; i < sizeof heads / sizeof *heads; ++i)
        for (size_t j = 0; j < sizeof used / sizeof *used; ++j, ++checked)
            if (direct(state, snapshot, start, maximum, heads[i], used[j])) {
                free(state);
                free(snapshot);
                return 1;
            }
    const int failed = expiry(state);
    free(state);
    free(snapshot);
    if (failed) {
        fputs("expiry integration failure\n", stderr);
        return 1;
    }
    printf("SeenTail direct vectors: %zu ring cases and expiry integration passed\n", checked);
    return 0;
}
