#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern uint64_t CORE_ABI test_seen_args_keep(const uint64_t *state, uint64_t *result);

struct vector {
    uint64_t capacity;
    uint64_t index_offset;
    uint64_t slots;
};

int main(void)
{
    static const struct vector vectors[] = {
        {1, 4096, 2}, {2, 4200, 4}, {3, 4312, 6},
        {16777215, 1610616832, 33554430}, {16777216, 1610616928, 33554432},
        {1, UINT64_MAX - 15, 2}, {16777216, UINT64_MAX - UINT64_C(134217735), 33554432},
        {0, 0, 0}, {UINT64_C(1) << 63, 8, 0}, {UINT64_MAX, 16, UINT64_MAX - 1},
    };
    const uint64_t canary = UINT64_C(0x8172635445362718);
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        const struct vector v = vectors[i];
        const uint64_t original[2] = {v.capacity, v.index_offset};
        uint64_t input[4] = {canary, v.capacity, v.index_offset, canary};
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            uint64_t output[4] = {canary, pattern ? UINT64_MAX : 0, pattern ? 0 : UINT64_MAX, canary};
            if (test_seen_args_keep(&input[1], &output[1]) != 0 ||
                output[1] != v.index_offset || output[2] != v.slots ||
                output[0] != canary || output[3] != canary ||
                input[0] != canary || input[3] != canary ||
                memcmp(&input[1], original, sizeof(original)) != 0) {
                fprintf(stderr, "Seen index vector %zu pattern %u failed\n", i, pattern);
                return 1;
            }
        }
    }
    puts("Seen index pointer ABI vectors passed");
    return 0;
}
