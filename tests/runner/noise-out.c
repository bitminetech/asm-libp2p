#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_libp2p_noise_out(void *conn, const uint64_t *requested, uint64_t *offset);

enum { conn_extent = 1680, flags_field = 8, used_field = 152,
       raw_field = 1624, capacity = 768, transport_flag = 64 };

static void put(unsigned char *conn, size_t field, uint64_t value)
{
    memcpy(conn + field, &value, sizeof value);
}

static int run(uint64_t used, uint64_t raw, uint64_t flags, uint64_t requested)
{
    _Alignas(8) unsigned char state[conn_extent + 16];
    unsigned char expected[sizeof state];
    const uint64_t guard = UINT64_C(0xfedcba9876543210);
    const uint64_t requested_before = requested;
    uint64_t output[3] = { guard, guard, guard };

    memset(state, 0xa5, sizeof state);
    unsigned char *conn = state + 8;
    put(conn, flags_field, flags);
    put(conn, used_field, used);
    put(conn, raw_field, raw);
    memcpy(expected, state, sizeof state);

    const int fits = requested <= capacity - used;
    if (fits) {
        put(expected + 8, used_field, used + requested);
        if (!(flags & transport_flag))
            put(expected + 8, raw_field, used + requested);
    }
    const uint64_t status = test_libp2p_noise_out(conn, &requested, &output[1]);

    if (status != (uint64_t)!fits || output[0] != guard || output[2] != guard ||
        output[1] != (fits ? used : guard) || requested != requested_before ||
        memcmp(state, expected, sizeof state)) {
        fprintf(stderr, "used=%" PRIu64 " raw=%" PRIu64 " flags=%" PRIx64
                        " requested=%" PRIu64 " status=%" PRIu64 " offset=%" PRIu64 "\n",
                used, raw, flags, requested, status, output[1]);
        return 1;
    }
    return 0;
}

int main(void)
{
    for (uint64_t used = 0; used <= capacity; ++used) {
        const uint64_t remaining = capacity - used;
        const uint64_t requests[] = { 0, 1, remaining, remaining + 1, UINT64_MAX };
        const uint64_t flags[] = { 0, transport_flag, UINT64_MAX, UINT64_MAX ^ transport_flag };
        for (size_t n = 0; n < sizeof requests / sizeof *requests; ++n)
            for (size_t f = 0; f < sizeof flags / sizeof *flags; ++f)
                if (run(used, used / 2, flags[f], requests[n]))
                    return 1;
    }
    puts("PASS Noise output reservation");
    return 0;
}
