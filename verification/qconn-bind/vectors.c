#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif

extern uint64_t CORE test_libp2p_qconn_bind(void *, const void *);

enum {
    CONN_FIELD = 1296, COUNT_FIELD = 1304, MAP_FIELD = 1496,
    HANDLE_FIELD = 1664, STRIDE = 1680, START = 2016, PAD = 8
};

static void put(unsigned char *base, uint64_t word, size_t width)
{
    for (size_t byte = 0; byte < width; ++byte)
        base[byte] = (unsigned char)(word >> (8 * byte));
}

static int verify_count(size_t count, unsigned *tested)
{
    const size_t map = START + count * STRIDE + PAD;
    const size_t extent = (map + count * 4 + PAD + 7) & ~(size_t)7;
    const size_t indices[] = {0, count / 2, count - 1};
    const uint32_t handle_slots[] = {
        0, (uint32_t)count - 1, (uint32_t)count, (uint32_t)count + 1,
        UINT32_C(0x80000000), UINT32_MAX
    };
    const uint64_t generations[] = {0, UINT64_C(0x80000000), UINT32_MAX};
    unsigned char *state = malloc(extent);
    unsigned char *expected = malloc(extent);
    if (state == NULL || expected == NULL) {
        free(state);
        free(expected);
        return 1;
    }
    memset(state, 0xa5, extent);
    put(state, extent, 8);
    put(state + CONN_FIELD, START, 8);
    put(state + COUNT_FIELD, count, 8);
    put(state + MAP_FIELD, map, 8);
    memcpy(expected, state, extent);
    int failed = 0;
    for (size_t i = 0; i < sizeof indices / sizeof *indices; ++i) {
        const size_t slot = START + indices[i] * STRIDE;
        for (size_t h = 0; h < sizeof handle_slots / sizeof *handle_slots; ++h) {
            const uint32_t key = handle_slots[h];
            for (size_t g = 0; g < sizeof generations / sizeof *generations; ++g) {
                const uint64_t handle = (generations[g] << 32) | key;
                _Alignas(8) unsigned char binding[16];
                unsigned char saved[16];
                put(binding, handle, 8);
                put(binding + 8, slot, 8);
                memcpy(saved, binding, sizeof saved);
                put(expected + slot + HANDLE_FIELD, handle, 8);
                if (key < count)
                    put(expected + map + key * 4, indices[i], 4);
                if (test_libp2p_qconn_bind(state, binding) != 0
                    || memcmp(state, expected, extent)
                    || memcmp(binding, saved, sizeof saved)) {
                    fprintf(stderr, "binding failed for count %zu, slot %zu, handle 0x%llx\n",
                            count, indices[i], (unsigned long long)handle);
                    failed = 1;
                    goto done;
                }
                ++*tested;
            }
        }
    }
done:
    free(expected);
    free(state);
    return failed;
}

int main(void)
{
    unsigned tested = 0;
    if (verify_count(1, &tested) || verify_count(17, &tested) || verify_count(65536, &tested))
        return 1;
    printf("QConnBind direct vectors: %u bindings passed\n", tested);
    return 0;
}
