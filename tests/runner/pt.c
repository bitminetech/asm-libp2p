#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* The x86-64 core uses the System V argument registers on Windows too. */
#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern int test_pt(const void *state, const uint64_t indices[2], uint64_t *offset);

static int lookup(uint64_t start, uint64_t peers, uint64_t topics,
                  uint64_t peer, uint64_t topic)
{
    const uint64_t extent = start + peers * topics * 64;
    uint64_t *state = calloc(extent / sizeof(uint64_t), sizeof(uint64_t));
    uint64_t *before = malloc(extent);
    if (!state || !before) {
        free(state);
        free(before);
        return 1;
    }

    state[0] = extent;
    state[167] = peers;
    state[169] = topics;
    state[170] = start;
    const uint64_t expected = start + (peer * topics + topic) * 64;
    state[expected / 8] = UINT64_C(0x123456789abcdef0);
    state[expected / 8 + 7] = UINT64_C(0xdeadbeef98765432);
    memcpy(before, state, extent);
    uint64_t indices[] = {peer, topic};
    uint64_t output[] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};

    const int status = test_pt(state, indices, &output[1]);
    const int failed = status || indices[0] != peer || indices[1] != topic ||
        output[0] != UINT64_MAX || output[1] != expected ||
        output[2] != UINT64_MAX || memcmp(state, before, extent);
    free(before);
    free(state);
    return failed;
}

int main(void)
{
    if (lookup(2008, 1, 1, 0, 0) ||
        lookup(4096, 8, 5, 3, 2) ||
        lookup(2048, 2, 17, 1, 0) ||
        lookup(2008, 2, 17, 0, 16) ||
        lookup(4096, 65535, 1, 65534, 0) ||
        lookup(2048, 2, 4096, 1, 4095)) {
        fputs("peer-by-topic pointer ABI vectors failed\n", stderr);
        return 1;
    }
    puts("peer-by-topic pointer ABI vectors passed");
    return 0;
}
