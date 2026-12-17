#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_candidates(const uint64_t *, const uint64_t *, uint64_t *, uint32_t *);

static const uint64_t bits[] = {
    0x0000000000000000, 0x0000000000000001, 0x000fffffffffffff,
    0x0010000000000000, 0x3ff0000000000000, 0x3ff0000000000001,
    0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff8000000000001,
    0x8000000000000000, 0x8000000000000001, 0x800fffffffffffff,
    0x8010000000000000, 0xbff0000000000000, 0xbff0000000000001,
    0xffefffffffffffff, 0xfff0000000000000, 0xfff8000000000001
};
enum { N = sizeof bits / sizeof bits[0], ROWS = N + 10, WORDS = 23 };

static double score(uint64_t raw) {
    double value;
    memcpy(&value, &raw, sizeof value);
    return value;
}

static void check(unsigned id, unsigned len, unsigned stride, uint64_t need,
                  uint64_t refuse, uint64_t floor, uint64_t now) {
    uint64_t peers[ROWS * WORDS], topics[ROWS * 24];
    uint64_t copy[ROWS * WORDS], saved[ROWS * 24];
    uint64_t control[8] = {len, stride * 8, need, refuse, floor, now, 77, 88};
    uint64_t expected[8];
    _Alignas(8) uint32_t list[ROWS + 4], want[ROWS + 4];
    memset(peers, 0x27, sizeof peers);
    memset(topics, 0x54, sizeof topics);
    memset(want, 0xb6, sizeof want);
    memcpy(list, want, sizeof want);
    memcpy(expected, control, sizeof expected);
    expected[0] = 0;
    for (unsigned i = 0; i < len; i++) {
        unsigned k = i < N ? 0 : i - N + 1;
        uint32_t state = k == 1 ? 0 : k == 2 ? UINT32_MAX : 1;
        uint64_t flags = k == 3 ? 1 : k == 4 ? 2 : 3;
        uint64_t stream = k == 5 ? UINT64_MAX : 0;
        uint64_t membership = k == 6 ? 2 : k == 7 ? 1 : k == 8 ? 255 : 3;
        uint64_t backoff = k == 9 ? UINT64_MAX : k == 10 ? 0 : 7;
        uint64_t value = bits[i % N];
        peers[i * WORDS] = (uint64_t)state << 32 | 0x1234;
        peers[i * WORDS + 9] = flags;
        peers[i * WORDS + 10] = stream;
        peers[i * WORDS + 20] = value;
        topics[i * stride] = membership;
        topics[i * stride + 2] = backoff;
        unsigned required = (need & 255) | 1;
        if (state != 1 || !(flags & 2) || stream == UINT64_MAX) continue;
        if ((need & 512) && !(flags & 1)) continue;
        if ((membership & required) != required || (membership & refuse & 255)) continue;
        if ((refuse & 256) && backoff > now) continue;
        if (score(value) < score(floor)) continue;
        want[2 + expected[0]++] = i;
    }
    memcpy(copy, peers, sizeof peers);
    memcpy(saved, topics, sizeof topics);
    if (test_candidates(peers, topics, control, list + 2) ||
        memcmp(list, want, sizeof list) || memcmp(control, expected, sizeof control) ||
        memcmp(peers, copy, sizeof peers) || memcmp(topics, saved, sizeof topics)) {
        fprintf(stderr, "candidate mismatch at %u\n", id);
        exit(1);
    }
}

int main(void) {
    const uint64_t need[] = {0, 2, 128, 512, 514, UINT64_MAX};
    const uint64_t refuse[] = {0, 1, 4, 256, 260};
    const uint64_t now[] = {6, 7, 8, UINT64_MAX};
    unsigned id = 0;
    check(++id, 0, 8, 0, 0, 0, 0);
    check(++id, 1, 8, 0, 0, 0, 0);
    for (unsigned i = 0; i < N; i++)
        for (unsigned j = 0; j < 6; j++)
            for (unsigned k = 0; k < 5; k++)
                for (unsigned m = 0; m < 4; m++)
                    for (unsigned s = 8; s <= 24; s += 8)
                        check(++id, ROWS, s, need[j], refuse[k], bits[i], now[m]);
    printf("Candidates %u cases passed\n", id);
    return 0;
}
