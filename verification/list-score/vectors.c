#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { TABLE_START = 2008, STRIDE = 184, SCORE = 160, PEERS = 65535 };
enum { STATE_SIZE = TABLE_START + STRIDE * PEERS, LIST_SIZE = 65536 };

/* The core uses the System V argument registers on Windows x86-64. */
#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_list_score(const uint32_t *list, const uint64_t *index,
                                    const unsigned char *state, uint64_t *result);

static _Alignas(8) unsigned char state[STATE_SIZE];
static _Alignas(8) uint32_t list[LIST_SIZE];

static void write_word(size_t offset, uint64_t value)
{
    for (unsigned i = 0; i < 8; ++i)
        state[offset + i] = (unsigned char)(value >> (8 * i));
}

int main(void)
{
    static const uint32_t peers[] = {0, 1, 255, 256, 32768, PEERS - 1};
    static const uint64_t indices[] = {0, 1, 255, 256, 32768, PEERS - 1};
    /* Include both signs of zeros/infinities, subnormal boundaries and NaN payloads. */
    static const uint64_t scores[] = {
        0, 1, UINT64_C(0x000fffffffffffff), UINT64_C(0x0010000000000000),
        UINT64_C(0x3ff0000000000000), UINT64_C(0x7fefffffffffffff),
        UINT64_C(0x7ff0000000000000), UINT64_C(0x7ff0000000000001),
        UINT64_C(0x7ff8123456789abc), UINT64_C(0x8000000000000000),
        UINT64_C(0x8000000000000001), UINT64_C(0xbff0000000000000),
        UINT64_C(0xfff0000000000000), UINT64_C(0xfff8000000000042),
        UINT64_C(0x0123456789abcdef), UINT64_MAX,
    };
    write_word(0, sizeof state);
    write_word(1328, TABLE_START);
    write_word(1336, PEERS);
    unsigned checked = 0;
    for (size_t a = 0; a < sizeof peers / sizeof peers[0]; ++a) {
        for (size_t b = 0; b < sizeof indices / sizeof indices[0]; ++b) {
            for (size_t c = 0; c < sizeof scores / sizeof scores[0]; ++c) {
                _Alignas(8) uint64_t index = indices[b];
                _Alignas(8) uint64_t output[] = {0xa5a5, 0xa5a5, 0x5a5a};
                const size_t address = TABLE_START + STRIDE * peers[a] + SCORE;
                list[index] = peers[a];
                write_word(address, scores[c]);
                unsigned char before[8];
                memcpy(before, state + address, sizeof before);
                assert(test_list_score(list, &index, state, &output[1]) == 0);
                assert(output[1] == scores[c]);
                assert(output[0] == 0xa5a5 && output[2] == 0x5a5a);
                assert(index == indices[b] && list[index] == peers[a]);
                assert(memcmp(before, state + address, sizeof before) == 0);
                ++checked;
            }
        }
    }
    printf("%u score lookup vectors passed\n", checked);
    return 0;
}
