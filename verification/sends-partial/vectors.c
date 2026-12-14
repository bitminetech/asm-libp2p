#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern uint64_t CORE_ABI test_sends_partial(
    const uint64_t *state, const uint64_t *query, uint64_t *output);

enum {
    state_size = 0,
    config = 1216 / 8,
    peer_offset = 1328 / 8,
    peer_count = 1336 / 8,
    topic_offset = 1344 / 8,
    topic_count = 1352 / 8,
    subscription_offset = 1360 / 8,
    peer_table = 2048 / 8,
    topic_table = 4096 / 8,
    subscription_table = 6144 / 8,
    peer_stride = 184 / 8,
    topic_stride = 456 / 8,
    subscription_stride = 64 / 8,
    peer_flags = 72 / 8,
    topic_flags = 8 / 8,
    count = 3
};

static int check(uint64_t enabled, uint64_t capability, uint64_t subscription,
                 uint64_t requested, uint64_t peer, uint64_t topic, uint64_t canary)
{
    uint64_t state[1024];
    for (size_t i = 0; i < sizeof(state) / sizeof(state[0]); ++i)
        state[i] = canary ^ (uint64_t)i;
    state[state_size] = sizeof(state);
    state[config] = enabled;
    state[peer_offset] = peer_table * 8;
    state[peer_count] = count;
    state[topic_offset] = topic_table * 8;
    state[topic_count] = count;
    state[subscription_offset] = subscription_table * 8;
    state[topic_table + topic * topic_stride + topic_flags] = requested;
    if (peer < count) {
        state[peer_table + peer * peer_stride + peer_flags] = capability;
        state[subscription_table + (peer * count + topic) * subscription_stride] =
            subscription;
    }

    uint64_t original[1024];
    memcpy(original, state, sizeof(state));
    uint64_t query[] = {canary, peer, topic, canary};
    uint64_t output[] = {canary, ~canary, canary};
    uint64_t expected = enabled != 0 && (capability & 64) != 0 &&
        (subscription & 16) != 0 && (requested & 4) != 0;
    uint64_t status = test_sends_partial(state, query + 1, output + 1);
    return status == 0 && output[0] == canary && output[1] == expected &&
        output[2] == canary && query[0] == canary && query[1] == peer &&
        query[2] == topic && query[3] == canary &&
        memcmp(state, original, sizeof(state)) == 0;
}

int main(void)
{
    static const uint64_t enabled[] = {0, 1, UINT64_MAX};
    static const uint64_t capabilities[] = {0, UINT64_MAX ^ UINT64_C(64), 64, UINT64_MAX};
    static const uint64_t requests[] = {0, 8, 4, UINT64_MAX};
    static const uint64_t canary = UINT64_C(0x8172635445362718);
    size_t tests = 0;
    for (size_t cfg = 0; cfg < sizeof(enabled) / sizeof(enabled[0]); ++cfg)
        for (size_t caps = 0; caps < sizeof(capabilities) / sizeof(capabilities[0]); ++caps)
            for (uint64_t flags = 0; flags < 4; ++flags)
                for (size_t want = 0; want < sizeof(requests) / sizeof(requests[0]); ++want)
                    for (uint64_t peer = 0; peer < count; ++peer)
                        for (uint64_t topic = 0; topic < count; ++topic) {
                            uint64_t selected = cfg == 0 && peer == 1 ? UINT64_MAX : peer;
                            uint64_t subscription = (UINT64_MAX ^ UINT64_C(24)) | (flags << 3);
                            if (!check(enabled[cfg], capabilities[caps], subscription,
                                       requests[want], selected, topic, canary ^ tests)) {
                                fprintf(stderr, "SendsPartial vector %zu failed\n", tests);
                                return 1;
                            }
                            ++tests;
                        }
    printf("SendsPartial: %zu aligned-buffer vectors passed\n", tests);
    return 0;
}
