#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN64) && (defined(__x86_64__) || defined(_M_X64))
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif
extern uint64_t CORE_ABI test_stream_append(void *state, const void *input);

enum {
    STATE_SIZE = 16384, STREAM_SIZE = 368, HEAD = 88, TAIL = 96, BYTES = 104,
    NEXT = 0, LENGTH = 8, SENT = 16, CHUNK_DATA = 24,
};

static void write_word(uint8_t *buffer, size_t offset, uint64_t value)
{
    for (size_t i = 0; i < 8; ++i) {
        buffer[offset + i] = (uint8_t)(value >> (8 * i));
    }
}

static int run_case(size_t serial, size_t stream, uint64_t new_length,
                    size_t count, uint64_t sent)
{
    _Alignas(16) uint8_t state[STATE_SIZE], expected[STATE_SIZE];
    _Alignas(16) uint8_t input[16], saved_input[16];
    const uint64_t ordered[] = {9232, 8208, 8720};
    const uint64_t new_chunk = 9744;
    const uint64_t none = UINT64_MAX;
    uint64_t before = 0;

    for (size_t i = 0; i < sizeof(state); ++i) {
        state[i] = (uint8_t)(13 * i + 73 * serial + (i >> 7));
    }
    write_word(state, 0, sizeof(state));
    write_word(state, 1312, 2048);
    write_word(state, 1320, 8);
    write_word(state, 1464, 8192);
    write_word(state, 1472, 8192);
    state[stream + 4] = 1;
    state[stream + 5] = state[stream + 6] = state[stream + 7] = 0;
    write_word(state, stream + HEAD, count ? ordered[0] : none);
    write_word(state, stream + TAIL, count ? ordered[count - 1] : none);
    for (size_t i = 0; i < count; ++i) {
        uint64_t length = 17 + 23 * i;
        uint64_t already_sent = i == 0 ? sent : 0;
        write_word(state, ordered[i] + NEXT, i + 1 < count ? ordered[i + 1] : none);
        write_word(state, ordered[i] + LENGTH, length);
        write_word(state, ordered[i] + SENT, already_sent);
        before += length - already_sent;
    }
    write_word(state, stream + BYTES, before);
    write_word(state, new_chunk + NEXT, none);
    write_word(state, new_chunk + LENGTH, new_length);
    write_word(state, new_chunk + SENT, 0);
    const uint64_t occupied[] = {9232, 8208, 8720, 9744};
    for (size_t i = 0; i < sizeof(occupied) / sizeof(occupied[0]); ++i) {
        write_word(state, occupied[i] - 16, 9);
        write_word(state, occupied[i] - 8, 0);
    }
    write_word(input, 0, stream);
    write_word(input, 8, new_chunk);
    memcpy(expected, state, sizeof(state));
    memcpy(saved_input, input, sizeof(input));

    if (count == 0) {
        write_word(expected, stream + HEAD, new_chunk);
    } else {
        write_word(expected, ordered[count - 1] + NEXT, new_chunk);
    }
    write_word(expected, stream + TAIL, new_chunk);
    write_word(expected, stream + BYTES, before + new_length);
    uint64_t result = test_stream_append(state, input);
    if (result != 0 || memcmp(state, expected, sizeof(state)) != 0 ||
        memcmp(input, saved_input, sizeof(input)) != 0) {
        fprintf(stderr, "StreamAppend case %zu failed (status %" PRIu64
                        ", queue %zu, length %" PRIu64 ", sent %" PRIu64 ")\n",
                serial, result, count, new_length, sent);
        return 1;
    }
    return 0;
}

int main(void)
{
    _Static_assert(2048 + STREAM_SIZE * 8 < 8192, "stream and chunk blocks overlap");
    _Static_assert(CHUNK_DATA + 472 < 512, "direct vectors overfill a heap block");
    const size_t slots[] = {2048, 2048 + STREAM_SIZE, 2048 + STREAM_SIZE * 7};
    const uint64_t lengths[] = {0, 1, 7, 8, 255, 256, 472};
    const uint64_t sent[] = {0, 1, 16, 17};
    size_t serial = 0;

    for (size_t i = 0; i < sizeof(slots) / sizeof(slots[0]); ++i) {
        for (size_t j = 0; j < sizeof(lengths) / sizeof(lengths[0]); ++j) {
            for (size_t count = 0; count <= 3; ++count) {
                for (size_t k = 0; k < (count ? sizeof(sent) / sizeof(sent[0]) : 1); ++k) {
                    if (run_case(++serial, slots[i], lengths[j], count, sent[k])) {
                        return 1;
                    }
                }
            }
        }
    }
    printf("StreamAppend: %zu aligned-buffer vectors passed\n", serial);
    return 0;
}
