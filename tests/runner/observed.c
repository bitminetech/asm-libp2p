/* Direct vectors for the internal fixed-output observed multiaddr encoder. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct address { uint64_t family, port; uint8_t ip[16]; };
struct encoded { uint64_t length; uint8_t bytes[24]; };
extern uint64_t test_observed(const struct address *, const uint64_t *, struct encoded *);

static int check(struct address address, uint64_t quic, size_t size, const uint8_t *expected) {
    struct { uint64_t before; struct encoded output; uint64_t after; } guarded;
    const struct address original = address;
    uint64_t selector = quic;
    memset(&guarded, 0xa5, sizeof guarded);
    if (test_observed(&address, &selector, &guarded.output) != 0 ||
        memcmp(&address, &original, sizeof address) != 0 || selector != quic ||
        guarded.before != UINT64_C(0xa5a5a5a5a5a5a5a5) ||
        guarded.after != UINT64_C(0xa5a5a5a5a5a5a5a5) ||
        guarded.output.length != size ||
        memcmp(guarded.output.bytes, expected, size) != 0)
        return 1;
    for (size_t i = size; i < sizeof guarded.output.bytes; ++i)
        if (guarded.output.bytes[i] != 0)
            return 1;
    return 0;
}

int main(void) {
    const struct address ip4 = {4, UINT64_C(0xff00112233445566), {192, 0, 2, 33, 0xa5}};
    const struct address ip6 = {6, 65535, {0x20, 1, 0x0d, 0xb8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12}};
    const uint8_t tcp4[] = {4, 192, 0, 2, 33, 6, 0x55, 0x66};
    const uint8_t quic4[] = {4, 192, 0, 2, 33, 0x91, 2, 0x55, 0x66, 0xcd, 3};
    const uint8_t tcp6[] = {41, 0x20, 1, 0x0d, 0xb8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
                            6, 0xff, 0xff};
    const uint8_t quic6[] = {41, 0x20, 1, 0x0d, 0xb8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
                             0x91, 2, 0xff, 0xff, 0xcd, 3};
    if (check(ip4, 0, sizeof tcp4, tcp4) || check(ip4, 1024, sizeof quic4, quic4) ||
        check(ip6, 0, sizeof tcp6, tcp6) || check(ip6, UINT64_MAX, sizeof quic6, quic6)) {
        fputs("libp2p_observed vector failed\n", stderr);
        return 1;
    }
    puts("libp2p_observed: 4 vectors passed");
    return 0;
}
