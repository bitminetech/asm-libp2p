#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern uint64_t CORE_ABI test_action_shrink(
    const uint64_t *requested, uint64_t *action_size, uint64_t *list_count);

struct vector {
    size_t prefix;
    size_t size;
    size_t requested;
};

int main(void)
{
    static const struct vector vectors[] = {
        {0, 32, 0}, {32, 32, 0}, {0, 32, 32}, {32, 40, 32},
        {40, 48, 40}, {48, 80, 80}, {1024, 262176, 0},
        {1024, 262176, 32}, {1024, 262176, 262168}, {262176, 32, 32},
    };
    const uint64_t canary = UINT64_C(0x8172635445362718);
    static uint64_t list[34000];
    static uint64_t expected[34000];

    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        const struct vector v = vectors[i];
        const size_t count_offset = 3;
        const size_t action_offset = 4 + v.prefix / 8;

        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            uint64_t request[3] = {canary, v.requested, canary};
            const uint64_t original[] = {canary, v.requested, canary};
            for (size_t j = 0; j < sizeof(list) / sizeof(list[0]); ++j)
                list[j] = pattern ? canary ^ j : UINT64_MAX - j;
            list[1] = sizeof(list) - sizeof(list[0]);
            list[2] = 24;
            list[count_offset] = v.prefix + v.size;
            if (v.prefix != 0) {
                list[4] = v.prefix;
                list[5] = 4;
                list[6] = 1;
                list[7] = v.prefix - 32;
            }
            list[action_offset] = v.size;
            list[action_offset + 1] = 4;
            list[action_offset + 2] = 2;
            list[action_offset + 3] = v.requested != 0 ? v.requested - 32 : 0;
            memcpy(expected, list, sizeof(list));
            expected[count_offset] = v.prefix + v.requested;
            expected[action_offset] = v.requested;
            if (test_action_shrink(&request[1], &list[action_offset], &list[count_offset]) != 0 ||
                memcmp(list, expected, sizeof(list)) != 0 ||
                memcmp(request, original, sizeof(request)) != 0) {
                fprintf(stderr, "Action shrink vector %zu pattern %u failed\n", i, pattern);
                return 1;
            }
        }
    }
    puts("Action shrink pointer ABI vectors passed");
    return 0;
}
