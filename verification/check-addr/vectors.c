#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif

extern uint64_t CORE test_libp2p_check_addr(const void *);
extern uint64_t CORE test_libp2p_check_event(const void *, const void *, const void *);

enum {
    ADDRESS_SIZE = 32, ADDRESS_PORT = 8, EVENT_ADDRESS = 24,
    ACCEPTED = 1, DIAL = 7, DATAGRAM = 24,
    ACCEPTED_SIZE = 56, DIAL_SIZE = 128, DATAGRAM_SIZE = 64,
    DIAL_ID_LENGTH = 56, DIAL_TRANSPORT = 112, QUIC_FIELD = 1520
};

static void put(unsigned char *bytes, size_t offset, uint64_t value)
{
    for (unsigned i = 0; i < 8; ++i)
        bytes[offset + i] = (unsigned char)(value >> (8 * i));
}

static uint64_t expected(uint64_t family, uint64_t port)
{
    return (family == 4 || family == 6) && port <= UINT16_MAX ? 0 : 2;
}

static int caller(unsigned kind, size_t extent, uint64_t family, uint64_t port)
{
    _Alignas(8) unsigned char event[DIAL_SIZE] = {0};
    _Alignas(8) unsigned char state[2048] = {0};
    unsigned char original[DIAL_SIZE];
    put(event, 0, extent);
    put(event, 8, kind);
    put(event, EVENT_ADDRESS, family);
    put(event, EVENT_ADDRESS + ADDRESS_PORT, port);
    if (kind == DIAL)
        put(event, DIAL_ID_LENGTH, 1);
    if (kind == DATAGRAM)
        put(state, QUIC_FIELD, 1);
    memcpy(original, event, sizeof event);

    _Alignas(8) unsigned char length[8];
    put(length, 0, extent);
    return test_libp2p_check_event(event, length, state) != expected(family, port)
        || memcmp(event, original, sizeof event);
}

int main(void)
{
    static const uint64_t families[] = {
        0, 1, 2, 3, 4, 5, 6, 7, 8, 0xf, 0x10004, UINT64_C(0x8000000000000004),
        UINT64_C(0x8000000000000006), UINT64_MAX - 1, UINT64_MAX
    };
    static const uint64_t ports[] = {
        0, 1, 80, 443, 32768, 65534, 65535, 65536, 65537,
        UINT64_C(0x100000001), UINT64_C(0x8000000000000000), UINT64_MAX
    };
    unsigned cases = 0;
    for (size_t f = 0; f < sizeof families / sizeof *families; ++f) {
        for (size_t p = 0; p < sizeof ports / sizeof *ports; ++p) {
            _Alignas(8) unsigned char address[ADDRESS_SIZE];
            unsigned char original[ADDRESS_SIZE];
            memset(address, 0xa5, sizeof address);
            put(address, 0, families[f]);
            put(address, ADDRESS_PORT, ports[p]);
            memcpy(original, address, sizeof address);
            if (test_libp2p_check_addr(address) != expected(families[f], ports[p])
                || memcmp(address, original, sizeof address)
                || caller(ACCEPTED, ACCEPTED_SIZE, families[f], ports[p])
                || caller(DIAL, DIAL_SIZE, families[f], ports[p])
                || caller(DATAGRAM, DATAGRAM_SIZE, families[f], ports[p])) {
                fprintf(stderr, "address validation mismatch at vector %zu/%zu\n", f, p);
                return 1;
            }
            ++cases;
        }
    }
    printf("CheckAddr direct vectors: %u family/port pairs and all three caller paths passed\n", cases);
    return 0;
}
