#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern uint64_t CORE_ABI test_partial_flags(
    const uint64_t *state, const uint64_t *query, uint64_t *output);

enum {
    config = 1216 / 8,
    peer_offset = 1328 / 8,
    topic_count = 1352 / 8,
    subscription_offset = 1360 / 8,
    peer_table = 2048 / 8,
    subscription_table = 4096 / 8,
    peer_stride = 184 / 8,
    peer_flags = 72 / 8,
    subscription_stride = 64 / 8
};

struct vector {
    uint64_t setting;
    uint64_t capabilities;
    uint64_t peer;
    uint64_t topic;
    uint64_t flags;
    uint64_t expected;
};

int main(void)
{
    static const struct vector vectors[] = {
        {0, 64, UINT64_MAX, UINT64_MAX, 24, 0},
        {1, 0, 0, UINT64_MAX, 24, 0},
        {1, UINT64_MAX ^ UINT64_C(64), 2, UINT64_MAX, 24, 0},
        {1, 64, 0, 0, 0, 0},
        {1, 64, 0, 2, 8, 1},
        {1, 64, 1, 0, 16, 2},
        {1, 64, 1, 1, 24, 3},
        {1, 64, 2, 2, UINT64_MAX, 3},
        {UINT64_MAX, 64, 2, 1, UINT64_MAX ^ UINT64_C(24), 0},
        {UINT64_MAX, UINT64_MAX, 1, 2, UINT64_C(0x8000000000000008), 1},
    };

    const uint64_t canary = UINT64_C(0x8172635445362718);
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        const struct vector *v = &vectors[i];
        for (unsigned pattern = 0; pattern < 2; ++pattern) {
            uint64_t state[640];
            for (size_t k = 0; k < 640; ++k)
                state[k] = pattern ? UINT64_MAX - k : k;
            state[config] = v->setting;
            state[peer_offset] = v->setting ? 2048 : UINT64_MAX;
            state[topic_count] = v->capabilities & 64 ? 3 : UINT64_MAX;
            state[subscription_offset] = v->topic < 3 ? 4096 : UINT64_MAX;
            if (v->peer < 3)
                state[peer_table + v->peer * peer_stride + peer_flags] = v->capabilities;
            if (v->topic < 3)
                state[subscription_table + (v->peer * 3 + v->topic) * subscription_stride] =
                    v->flags;

            uint64_t original_state[640];
            memcpy(original_state, state, sizeof(state));
            uint64_t query[] = {canary, v->peer, v->topic, canary};
            uint64_t output[] = {canary, pattern ? UINT64_MAX : canary, canary};
            if (test_partial_flags(state, query + 1, output + 1) != 0 ||
                output[0] != canary || output[1] != v->expected || output[2] != canary ||
                query[0] != canary || query[1] != v->peer ||
                query[2] != v->topic || query[3] != canary ||
                memcmp(state, original_state, sizeof(state)) != 0) {
                fprintf(stderr, "Partial flags vector %zu pattern %u failed\n", i, pattern);
                return 1;
            }
        }
    }
    puts("Partial flags aligned-buffer vectors passed");
    return 0;
}
