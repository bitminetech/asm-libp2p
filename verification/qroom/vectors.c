#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern uint64_t CORE_ABI test_qroom(const uint64_t *events, uint64_t *room);

struct vector {
    uint64_t size;
    uint64_t offset;
    uint64_t count;
    uint64_t expected;
};

int main(void)
{
    /* The lookup reads only the three header words. These cases include both
       the initialized event list and independent arithmetic boundaries. */
    static const struct vector vectors[] = {
        {24, 24, 0, 0}, {23, 24, 0, 0},
        {80, 24, 0, 56}, {80, 24, 48, 8}, {80, 24, 56, 0}, {80, 24, 57, 0},
        {262168, 24, 0, 262144}, {262168, 24, 262136, 8}, {262168, 24, 262144, 0},
        {80, 32, 16, 32}, {80, 81, 0, 0}, {80, UINT64_MAX, 1, 0},
        {80, 24, UINT64_MAX, 0}, {UINT64_MAX, UINT64_MAX, 0, 0},
        {UINT64_MAX, 24, 0, UINT64_MAX - 24},
    };
    const uint64_t canary = UINT64_C(0x8172635445362718);
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        const struct vector v = vectors[i];
        const uint64_t original[3] = {v.size, v.offset, v.count};
        uint64_t input[5] = {canary, v.size, v.offset, v.count, canary};
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            uint64_t output[3] = {canary, pattern ? UINT64_MAX : 0, canary};
            if (test_qroom(&input[1], &output[1]) != 0 || output[1] != v.expected ||
                output[0] != canary || output[2] != canary ||
                input[0] != canary || input[4] != canary ||
                memcmp(&input[1], original, sizeof(original)) != 0) {
                fprintf(stderr, "QUIC event room vector %zu pattern %u failed\n", i, pattern);
                return 1;
            }
        }
    }
    puts("QUIC event room pointer ABI vectors passed");
    return 0;
}
