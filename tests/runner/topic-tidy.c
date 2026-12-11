#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

struct topic_prefix {
    uint64_t used;
    uint64_t flags;
    uint8_t leading[272];
    uint64_t mesh;
    uint64_t fanout;
    uint8_t trailing[8];
    uint64_t peers;
};

_Static_assert(offsetof(struct topic_prefix, flags) == 8, "flags word");
_Static_assert(offsetof(struct topic_prefix, mesh) == 288, "mesh word");
_Static_assert(offsetof(struct topic_prefix, fanout) == 296, "fanout word");
_Static_assert(offsetof(struct topic_prefix, peers) == 312, "subscriber word");
_Static_assert(sizeof(struct topic_prefix) == 320, "borrowed topic extent");

extern uint64_t ASM_ABI test_topic_tidy(struct topic_prefix *topic);

int main(void)
{
    static const struct {
        uint64_t used, flags, peers, mesh, fanout, after;
    } vectors[] = {
        {1, 0, 0, 0, 0, 0}, {0, 0, 0, 0, 0, 0}, {UINT64_MAX, 0, 0, 0, 0, 0},
        {1, 1, 0, 0, 0, 1}, {1, 2, 0, 0, 0, 1}, {1, 4, 0, 0, 0, 1},
        {1, 8, 0, 0, 0, 1}, {9, UINT64_C(1) << 63, 0, 0, 0, 9},
        {1, 0, 1, 0, 0, 1}, {1, 0, 0, 1, 0, 1}, {1, 0, 0, 0, 1, 1},
        {9, UINT64_MAX, UINT64_MAX, UINT64_MAX, UINT64_MAX, 9},
        {0, 1, 2, 3, 4, 0},
    };
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        struct {
            uint64_t lower;
            struct topic_prefix topic;
            uint64_t upper;
        } guarded, expected;
        memset(&guarded, 0xa5, sizeof(guarded));
        guarded.topic.used = vectors[i].used;
        guarded.topic.flags = vectors[i].flags;
        guarded.topic.peers = vectors[i].peers;
        guarded.topic.mesh = vectors[i].mesh;
        guarded.topic.fanout = vectors[i].fanout;
        memcpy(&expected, &guarded, sizeof(expected));
        expected.topic.used = vectors[i].after;
        if (test_topic_tidy(&guarded.topic) != 0 ||
            memcmp(&guarded, &expected, sizeof(guarded)) != 0) {
            fprintf(stderr, "topic cleanup vector %zu failed\n", i);
            return 1;
        }
    }
    puts("topic cleanup pointer ABI vectors passed");
    return 0;
}
