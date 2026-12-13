#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_libp2p_quic_need(const void *action, uint64_t *room);

struct vector {
    uint64_t kind, size, count, expected;
};

static int run(struct vector v)
{
    static _Alignas(8) unsigned char record[65536];
    static unsigned char before[sizeof record];
    struct {
        uint64_t left, room, right;
    } output = { UINT64_C(0x0123456789abcdef), UINT64_MAX, UINT64_C(0xe0ffee0011223344) };

    memset(record, 0xa5, sizeof record);
    memcpy(record, &v.size, sizeof v.size);
    memcpy(record + 8, &v.kind, sizeof v.kind);
    if (v.kind == 1 || v.kind == 7)
        memcpy(record + (v.kind == 1 ? 56 : 24), &v.count, sizeof v.count);
    memcpy(before, record, sizeof record);
    const uint64_t status = test_libp2p_quic_need(record, &output.room);

    if (status || output.room != v.expected ||
        output.left != UINT64_C(0x0123456789abcdef) ||
        output.right != UINT64_C(0xe0ffee0011223344) ||
        memcmp(record, before, sizeof record)) {
        fprintf(stderr, "kind=%" PRIu64 " size=%" PRIu64 " count=%" PRIu64
                        " status=%" PRIu64 " room=%" PRIu64 " expected=%" PRIu64 "\n",
                        v.kind, v.size, v.count, status, output.room, v.expected);
        return 1;
    }

    return 0;
}

int main(void)
{
    static const struct vector vectors[] = {
        { 1, 64, 0, 64 },
        { 1, 80, 9, 80 },
        { 1, 65536, 65472, 65536 },
        { 2, 24, 0, 0 },
        { 3, 216, 0, 16384 },
        { 4, 48, 0, 16384 },
        { 5, 48, 0, 16384 },
        { 6, 40, 0, 1024 },
        { 7, 32, 0, 64 },
        { 7, 40, 1, 80 },
        { 7, 48, 9, 208 },
        { 7, 65536, 65504, 1048128 },
        { 8, 24, 0, 1024 },
        { 9, 32, 0, 1024 },
        { 10, 32, 0, 1024 }
    };

    for (size_t i = 0; i < sizeof vectors / sizeof *vectors; ++i)
        if (run(vectors[i]))
            return 1;

    printf("PASS quic need (%zu vectors)\n", sizeof vectors / sizeof *vectors);
    return 0;
}
