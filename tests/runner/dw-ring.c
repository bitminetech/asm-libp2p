#define _DEFAULT_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

extern uint64_t test_dw_ring(const void *state, const uint64_t *peer, uint64_t *offset);

enum {
    SIZE_WORD = 0,
    PEER_COUNT_WORD = 1336 / 8,
    SLOTS_WORD = 1176 / 8,
    RING_START_WORD = 1480 / 8,
    START = 4096,
    STRIDE = 48,
};

int main(void)
{
    static const struct {
        uint64_t peers;
        uint64_t slots;
        uint64_t peer;
        uint64_t expected;
    } vectors[] = {
        {1, 0, 0, 4096},
        {65535, 0, 65534, 4096},
        {1, 1, 0, 4096},
        {2, 1, 1, 4144},
        {3, 2, 2, 4288},
        {65535, 4096, 65534, UINT64_C(12884512768)},
    };
    const uint64_t guard = UINT64_C(0xcafe12345678babe);
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        const size_t extent = START + vectors[i].peers * vectors[i].slots * STRIDE;
        uint64_t *state = mmap(NULL, extent, PROT_READ | PROT_WRITE,
            MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (state == MAP_FAILED) {
            perror("map IDONTWANT ring fixture");
            return 1;
        }
        state[SIZE_WORD] = extent;
        state[PEER_COUNT_WORD] = vectors[i].peers;
        state[SLOTS_WORD] = vectors[i].slots;
        state[RING_START_WORD] = START;
        if (vectors[i].slots != 0)
            state[vectors[i].expected / 8] = guard;
        uint8_t before[START];
        memcpy(before, state, sizeof(before));
        uint64_t input[3] = {guard, vectors[i].peer, guard};
        uint64_t output[3] = {guard, UINT64_MAX, guard};
        uint64_t status = test_dw_ring(state, &input[1], &output[1]);
        const int unchanged = memcmp(state, before, sizeof(before)) == 0 &&
            (vectors[i].slots == 0 || state[vectors[i].expected / 8] == guard);
        if (munmap(state, extent) != 0 || status != 0 || !unchanged ||
            input[0] != guard || input[1] != vectors[i].peer || input[2] != guard ||
            output[0] != guard || output[1] != vectors[i].expected || output[2] != guard) {
            fprintf(stderr, "IDONTWANT ring vector %zu failed\n", i);
            return 1;
        }
    }
    puts("IDONTWANT ring pointer ABI vectors passed");
    return 0;
}
