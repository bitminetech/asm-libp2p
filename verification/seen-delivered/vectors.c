#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern uint64_t CORE_ABI test_seen_delivered(
    const uint64_t *query, const uint16_t *deliverers, uint64_t *membership);

struct vector {
    uint64_t peer;
    uint64_t count;
    uint16_t slots[12];
    uint64_t expected;
};

int main(void)
{
    static const struct vector vectors[] = {
        {42, 0, {42}, 0},
        {0, 0, {0}, 0},
        {0, 1, {0}, 1},
        {42, 2, {42, 3}, 1},
        {42, 2, {3, 42}, 1},
        {42, 2, {3, 7, 42}, 0},
        {65535, 12, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 65535}, 1},
        {11, 12, {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 65535}, 0},
        {65536, 1, {0}, 0},
        {UINT64_MAX, 1, {65535}, 0},
    };
    const uint64_t canary = UINT64_C(0x8172635445362718);
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        const struct vector *v = &vectors[i];
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            const uint64_t original_query[] = {canary, v->peer, v->count, canary};
            uint64_t query[4];
            memcpy(query, original_query, sizeof(query));
            _Alignas(8) uint16_t table[20];
            for (size_t k = 0; k < 20; ++k)
                table[k] = pattern ? (uint16_t)(0x6571 + k) : (uint16_t)(0x6a01 - k);
            memcpy(table + 4, v->slots, sizeof(v->slots));
            uint16_t original_table[20];
            memcpy(original_table, table, sizeof(table));
            uint64_t output[3] = {canary, pattern ? UINT64_MAX : canary, canary};
            if (test_seen_delivered(query + 1, table + 4, output + 1) != 0 ||
                output[0] != canary || output[1] != v->expected || output[2] != canary ||
                memcmp(query, original_query, sizeof(query)) != 0 ||
                memcmp(table, original_table, sizeof(table)) != 0) {
                fprintf(stderr, "Seen delivered vector %zu pattern %u failed\n", i, pattern);
                return 1;
            }
        }
    }
    puts("Seen delivered pointer ABI vectors passed");
    return 0;
}
