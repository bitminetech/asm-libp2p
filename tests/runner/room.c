#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_room(const uint64_t *actions, const uint64_t *reserve,
                                  uint64_t *room);

struct room_vector {
    uint64_t size;
    uint64_t count;
    uint64_t reserve;
    uint64_t expect;
};

int main(void)
{
    /* Values follow the pinned ActionList capacity contract. */
    static const struct room_vector vectors[] = {
        {24, 0, 0, 0}, {23, 0, 0, 0},
        {4119, 0, 4096, 0}, {4120, 0, 4096, 0}, {4121, 0, 4096, 1},
        {8192, 96, 4096, 3976}, {80, 56, 0, 0}, {80, 57, 0, 0},
        {80, UINT64_MAX, 64, 0}, {80, 0, UINT64_MAX, 0},
        {UINT64_MAX, UINT64_MAX, UINT64_MAX, 0}, {UINT64_MAX, 0, 0, UINT64_MAX - 24},
    };
    const uint64_t canary = UINT64_C(0x8172635445362718);
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        const struct room_vector v = vectors[i];
        uint64_t actions[3] = {v.size, 24, v.count};
        uint64_t reserve[3] = {canary, v.reserve, canary};
        uint64_t room[3] = {canary, UINT64_MAX, canary};
        uint64_t original[3];
        /* A non-payload header field has no effect on the arithmetic. */
        if (i == 11)
            actions[1] = UINT64_MAX;
        memcpy(original, actions, sizeof(actions));
        if (test_room(actions, &reserve[1], &room[1]) != 0 ||
            room[1] != v.expect || room[0] != canary || room[2] != canary ||
            reserve[0] != canary || reserve[1] != v.reserve || reserve[2] != canary ||
            memcmp(actions, original, sizeof(actions)) != 0) {
            fprintf(stderr, "core action room vector %zu failed\n", i);
            return 1;
        }
    }
    puts("core action room pointer ABI vectors passed");
    return 0;
}
