#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif

extern uint64_t CORE test_libp2p_qconn_of(const void *, const uint64_t *, uint64_t *);

enum {
    CONN_FIELD = 1296, COUNT_FIELD = 1304, MAP_FIELD = 1496, STRIDE = 1680,
    PHASE = 4, FLAGS = 8, HANDLE = 1664, QUIC = 1024, START = 2016
};

static void put(unsigned char *base, uint64_t word, size_t width)
{
    for (size_t i = 0; i < width; ++i)
        base[i] = (unsigned char)(word >> (8 * i));
}

static int verify_count(size_t count, unsigned *tested)
{
    const size_t map = START + count * STRIDE + 8;
    const size_t extent = (map + count * 4 + 7) & ~(size_t)7;
    const uint32_t keys[] = {0, (uint32_t)count - 1, (uint32_t)count, UINT32_C(0x80000000), UINT32_MAX};
    const uint32_t indices[] = {0, (uint32_t)count / 2, (uint32_t)count - 1, (uint32_t)count, UINT32_MAX};
    const uint64_t phases[] = {0, 1, UINT32_C(0x80000000)};
    const uint64_t flags[] = {0, UINT64_MAX ^ QUIC, QUIC};
    const uint64_t generations[] = {0, UINT64_C(0x80000000), UINT32_MAX};
    unsigned char *state = calloc(extent, 1);
    if (state == NULL)
        return 1;
    put(state, extent, 8);
    put(state + CONN_FIELD, START, 8);
    put(state + COUNT_FIELD, count, 8);
    put(state + MAP_FIELD, map, 8);

    int failed = 0;
    for (size_t k = 0; k < sizeof keys / sizeof *keys; ++k)
        for (size_t j = 0; j < sizeof indices / sizeof *indices; ++j)
            for (size_t p = 0; p < sizeof phases / sizeof *phases; ++p)
                for (size_t f = 0; f < sizeof flags / sizeof *flags; ++f)
                    for (size_t g = 0; g < sizeof generations / sizeof *generations; ++g)
                        for (unsigned mismatch = 0; mismatch < 2; ++mismatch) {
                            const uint32_t key = keys[k], index = indices[j];
                            const uint64_t handle = (generations[g] << 32) | key;
                            const uint64_t stored = handle ^ ((uint64_t)mismatch << 63);
                            const uint64_t offset = START + (uint64_t)index * STRIDE;
                            const uint64_t expected = key < count && index < count
                                && phases[p] && (flags[f] & QUIC) && !mismatch ? offset : 0;
                            if (key < count)
                                put(state + map + (size_t)key * 4, index, 4);
                            if (index < count) {
                                put(state + offset + PHASE, phases[p], 4);
                                put(state + offset + FLAGS, flags[f], 8);
                                put(state + offset + HANDLE, stored, 8);
                            }
                            uint64_t result = UINT64_MAX;
                            if (test_libp2p_qconn_of(state, &handle, &result) || result != expected) {
                                fprintf(stderr, "lookup failed for count %zu, key %u, row %u\n", count, key, index);
                                failed = 1;
                                goto done;
                            }
                            ++*tested;
                        }
done:
    free(state);
    return failed;
}

int main(void)
{
    unsigned tested = 0;
    if (verify_count(1, &tested) || verify_count(17, &tested) || verify_count(65536, &tested))
        return 1;
    printf("QConnOf direct vectors: %u lookups passed\n", tested);
    return 0;
}
