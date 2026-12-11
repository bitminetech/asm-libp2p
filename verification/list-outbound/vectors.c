#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { TABLE_START = 2008, STRIDE = 184, FLAGS = 72, PEERS = 65535 };
enum { STATE_SIZE = TABLE_START + STRIDE * PEERS, LIST_SIZE = 65536 };

/* The core uses the System V argument registers on Windows x86-64. */
#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_list_outbound(const uint32_t *list, const uint64_t *index,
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
    static const uint64_t flags[] = {0, 1, 2, 3, UINT64_MAX - 1, UINT64_MAX};
    write_word(0, sizeof state);
    write_word(1328, TABLE_START);
    write_word(1336, PEERS);
    unsigned checked = 0;
    for (size_t a = 0; a < sizeof peers / sizeof peers[0]; ++a) {
        for (size_t b = 0; b < sizeof indices / sizeof indices[0]; ++b) {
            for (size_t c = 0; c < sizeof flags / sizeof flags[0]; ++c) {
                _Alignas(8) uint64_t index = indices[b];
                _Alignas(8) uint64_t output[] = {0xa5a5, 0xa5a5, 0x5a5a};
                const size_t address = TABLE_START + STRIDE * peers[a] + FLAGS;
                list[index] = peers[a];
                write_word(address, flags[c]);
                unsigned char before[8];
                memcpy(before, state + address, sizeof before);
                assert(test_list_outbound(list, &index, state, &output[1]) == 0);
                assert(output[1] == (flags[c] & 1));
                assert(output[0] == 0xa5a5 && output[2] == 0x5a5a);
                assert(index == indices[b] && list[index] == peers[a]);
                assert(memcmp(before, state + address, sizeof before) == 0);
                ++checked;
            }
        }
    }
    printf("%u outbound lookup vectors passed\n", checked);
    return 0;
}
