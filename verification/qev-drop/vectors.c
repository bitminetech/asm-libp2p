#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN64) && (defined(__x86_64__) || defined(_M_X64))
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif
extern uint64_t CORE_ABI test_qev_drop(void *events, const void *accepted);

enum { HEADER = 24, CAPACITY = 262144, GUARD = 32, TOTAL = GUARD + HEADER + CAPACITY + GUARD };

static _Alignas(16) uint8_t storage[TOTAL], expected[TOTAL];

static void write_word(uint8_t *buffer, size_t offset, uint64_t value)
{
    for (size_t i = 0; i < 8; ++i) {
        buffer[offset + i] = (uint8_t)(value >> (8 * i));
    }
}

static int run_case(size_t serial, size_t records, int mixed, uint64_t drop)
{
    static const uint64_t widths[] = {24, 32, 32, 32};
    static const uint64_t kinds[] = {5, 3, 6, 7};
    uint8_t *events = storage + GUARD;
    _Alignas(8) uint8_t input[8], retained_input[8];
    size_t used = 0;
    size_t removed = 0;

    for (size_t i = 0; i < sizeof(storage); ++i) {
        storage[i] = (uint8_t)(29 * i + 37 * serial + (i >> 6));
    }
    for (size_t index = 0; index < records; ++index) {
        size_t mode = mixed ? (index + serial) % 4 : 3;
        uint64_t width = widths[mode];
        if (used + width > CAPACITY) {
            return 1;
        }
        write_word(events, HEADER + used, width);
        write_word(events, HEADER + used + 8, kinds[mode]);
        used += width;
        if (index < drop) {
            removed = used;
        }
    }

    write_word(events, 0, HEADER + CAPACITY);
    write_word(events, 8, HEADER);
    write_word(events, 16, used);
    write_word(input, 0, drop);
    memcpy(retained_input, input, sizeof(input));
    memcpy(expected, storage, sizeof(storage));
    uint8_t *expected_events = expected + GUARD;
    write_word(expected_events, 16, used - removed);
    memcpy(expected_events + HEADER, events + HEADER + removed, used - removed);

    uint64_t status = test_qev_drop(events, input);
    if (status != 0 || memcmp(storage, expected, sizeof(storage)) != 0 ||
        memcmp(input, retained_input, sizeof(input)) != 0) {
        fprintf(stderr, "QEvDrop case %zu failed (status %" PRIu64 ", records %zu, drop %" PRIu64 ")\n",
                serial, status, records, drop);
        return 1;
    }
    return 0;
}

int main(void)
{
    static const size_t sizes[] = {0, 1, 2, 3, 8, 31, 256, 1024, 4096, 8192};
    size_t serial = 0;
    for (size_t index = 0; index < sizeof(sizes) / sizeof(sizes[0]); ++index) {
        size_t records = sizes[index];
        uint64_t drops[] = {0, 1, 2, records / 2, (records ? records - 1 : 0),
                            records, records + 1, UINT64_MAX};
        for (size_t request = 0; request < sizeof(drops) / sizeof(drops[0]); ++request) {
            for (int mixed = 0; mixed <= 1; ++mixed) {
                if (run_case(++serial, records, mixed, drops[request])) {
                    return 1;
                }
            }
        }
    }
    printf("QEvDrop: %zu aligned-buffer vectors passed\n", serial);
    return 0;
}
