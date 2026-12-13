#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_libp2p_event_room(const void *state, const void *event, uint64_t *room);

enum {
    state_header = 2008,
    peer_count = 1336,
    peer_offset = 1328,
    peer_stride = 184,
    maximum_peers = 65535,
    list_offset = 1504,
    list_capacity = 262144,
    list_header = 24,
    max_event = 65600
};

struct vector {
    uint64_t kind, size, received, peers, used, expected;
};

static void word(unsigned char *buffer, size_t offset, uint64_t value)
{
    memcpy(buffer + offset, &value, sizeof value);
}

static int run(struct vector v)
{
    static _Alignas(8) unsigned char state[state_header + maximum_peers * peer_stride +
                                           list_header + list_capacity];
    static unsigned char previous_state[sizeof state];
    static _Alignas(8) unsigned char event[max_event];
    static unsigned char previous_event[sizeof event];
    struct {
        uint64_t left, room, right;
    } output = { UINT64_C(0x0123456789abcdef), ~v.expected, UINT64_C(0xe0ffee0011223344) };

    const size_t list = state_header + v.peers * peer_stride;
    const size_t state_size = list + list_header + list_capacity;
    memset(state, 0x5a, state_size);
    word(state, 0, state_size);
    word(state, peer_offset, state_header);
    word(state, peer_count, v.peers);
    word(state, list_offset, list);
    word(state, list, list_header + list_capacity);
    word(state, list + 8, list_header);
    word(state, list + 16, v.used);
    memset(event, 0xa5, sizeof event);
    word(event, 0, v.size);
    word(event, 8, v.kind);
    if (v.kind == 4)
        word(event, 24, v.received);
    if (v.kind == 24)
        word(event, 56, v.size == max_event ? 65535 : v.size - 64);
    memcpy(previous_state, state, state_size);
    memcpy(previous_event, event, sizeof event);

    const uint64_t status = test_libp2p_event_room(state, event, &output.room);
    if (status || output.room != v.expected ||
        output.left != UINT64_C(0x0123456789abcdef) ||
        output.right != UINT64_C(0xe0ffee0011223344) ||
        memcmp(previous_state, state, state_size) ||
        memcmp(previous_event, event, sizeof event)) {
        fprintf(stderr, "kind=%" PRIu64 " size=%" PRIu64 " used=%" PRIu64
                        " status=%" PRIu64 " room=%" PRIu64 " expected=%" PRIu64 "\n",
                v.kind, v.size, v.used, status, output.room, v.expected);
        return 1;
    }
    return 0;
}

int main(void)
{
    static const struct vector vectors[] = {
        { 3, 32, 0, 1, 0, 16384 },
        { 4, 32, 0, 1, 0, 64 },
        { 4, 40, 1, 1, 0, 80 },
        { 4, 40, 8, 1, 0, 192 },
        { 4, 65568, 65536, 1, 0, 1048640 },
        { 6, 32, 0, 1, 0, 16384 },
        { 8, 24, 0, 1, 0, 16384 },
        { 21, 32, 0, 0, 0, 288 },
        { 21, 32, 0, 1, 0, 304 },
        { 21, 32, 0, 1024, 0, 16672 },
        { 21, 32, 0, 65535, 0, 1048848 },
        { 24, 64, 0, 1, 0, 0 },
        { 24, 64, 0, 1, 262072, 0 },
        { 24, 64, 0, 1, 262080, 0 },
        { 24, 64, 0, 1, 262088, UINT64_MAX },
        { 24, 64, 0, 1, 262144, UINT64_MAX },
        { 24, 65592, 0, 1, 196552, 0 },
        { 24, 65592, 0, 1, 196560, UINT64_MAX },
        { 24, 65600, 0, 1, 196544, 0 },
        { 0, 16, 0, 0, 0, 1024 },
        { 25, 16, 0, 0, 0, 1024 },
        { UINT64_MAX, 16, 0, 0, 0, 1024 }
    };
    size_t tested = 0;
    for (size_t i = 0; i < sizeof vectors / sizeof *vectors; ++i, ++tested)
        if (run(vectors[i]))
            return 1;

    for (uint64_t kind = 1; kind < 24; ++kind) {
        if (kind == 3 || kind == 4 || kind == 6 || kind == 8 || kind == 21)
            continue;
        if (run((struct vector){ kind, 64, 0, 1, 0, 1024 }))
            return 1;
        tested++;
    }
    printf("PASS event room (%zu vectors)\n", tested);
    return 0;
}
