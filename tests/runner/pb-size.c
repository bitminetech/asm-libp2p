#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t test_pb_size(const uint64_t *, const uint64_t *, uint64_t *);
extern uint64_t test_pb_size_wrapped(uint64_t, uint64_t);

static unsigned varint_bytes(uint64_t word) {
    unsigned bytes = 1;
    while (word >= 128) {
        word /= 128;
        ++bytes;
    }
    return bytes;
}

static void check(uint64_t field, uint64_t len) {
    const uint64_t marker = UINT64_C(0x938d673da4bc9e17);
    uint64_t out[3] = {marker, marker, marker};
    const unsigned overhead = varint_bytes((field << 3) | 2) + varint_bytes(len);
    const unsigned overflow = len > UINT64_MAX - overhead;
    const uint64_t expected = overflow ? marker : len + overhead;
    if (test_pb_size(&field, &len, &out[1]) != (overflow ? 5 : 0) ||
        out[0] != marker || out[1] != expected || out[2] != marker ||
        test_pb_size_wrapped(field, len) != len + overhead) {
        fprintf(stderr, "protobuf size mismatch at field=%llu length=%llu\n",
                (unsigned long long)field, (unsigned long long)len);
        exit(1);
    }
    out[1] = marker;
    const unsigned alias_overhead = varint_bytes((field << 3) | 2) + varint_bytes(field);
    const unsigned alias_overflow = field > UINT64_MAX - alias_overhead;
    if (test_pb_size(&field, &field, &out[1]) != (alias_overflow ? 5 : 0) ||
        out[0] != marker || out[1] != (alias_overflow ? marker : field + alias_overhead) ||
        out[2] != marker) {
        fprintf(stderr, "protobuf size input alias mismatch\n");
        exit(1);
    }
}

int main(void) {
    const uint64_t fields[] = {0, 1, 15, 16, 2047, 2048, 536870911,
                               UINT64_C(1) << 61, UINT64_MAX};
    for (unsigned i = 0; i < sizeof(fields) / sizeof(fields[0]); ++i) {
        check(fields[i], 0);
        for (unsigned bit = 7; bit < 64; bit += 7) {
            const uint64_t boundary = UINT64_C(1) << bit;
            check(fields[i], boundary - 1);
            check(fields[i], boundary);
            check(fields[i], boundary + 1);
        }
        for (unsigned near_max = 0; near_max <= 24; ++near_max)
            check(fields[i], UINT64_MAX - near_max);
    }
    puts("protobuf size pointer ABI and inline caller vectors passed");
}
