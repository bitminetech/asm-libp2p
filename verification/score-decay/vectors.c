#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern uint64_t test_score_decay(uint64_t *state);

enum { PEERS = 2048, TOPICS = 2688, ROWS = 4096, EXTENT = 4736 };
static const unsigned factors[] = {360, 384, 432, 448};
static const uint64_t one = UINT64_C(0x3ff0000000000000);
static const uint64_t unit = UINT64_C(0x0010000000000000);

static int check(unsigned peers, unsigned topics, unsigned live, unsigned used,
                 unsigned flags, unsigned scoring, unsigned snap) {
    uint64_t state[EXTENT / 8], expected[EXTENT / 8];
    memset(state, 0xa5, sizeof state);
    state[1328 / 8] = PEERS;
    state[1336 / 8] = peers;
    state[1344 / 8] = TOPICS;
    state[1352 / 8] = topics;
    state[1360 / 8] = ROWS;
    state[920 / 8] = scoring;
    state[976 / 8] = snap ? one : 0;
    state[1032 / 8] = one - unit;
    for (unsigned i = 0; i < peers; i++) {
        state[(PEERS + i * 184) / 8] = 19 + ((uint64_t)((live >> i) & 1) * (i + 1) << 32);
        state[(PEERS + i * 184 + 128) / 8] = one + i * unit;
    }
    for (unsigned j = 0; j < topics; j++) {
        unsigned t = TOPICS + j * 456;
        state[t / 8] = ((used >> j) & 1) ? 9 : 0;
        state[(t + 8) / 8] = 5 + 2 * ((flags >> j) & 1);
        for (unsigned k = 0; k < 4; k++)
            state[(t + factors[k]) / 8] = one - (k + j + 1) * unit;
    }
    for (unsigned r = 0; r < peers * topics; r++)
        for (unsigned k = 0; k < 4; k++)
            state[(ROWS + r * 64 + 24) / 8 + k] = one + r * unit;
    memcpy(expected, state, sizeof state);
    for (unsigned i = 0; i < peers; i++) {
        if (!((live >> i) & 1)) continue;
        unsigned p = (PEERS + i * 184 + 128) / 8;
        expected[p] = (snap && !i) ? 0 : state[p] - unit;
        for (unsigned j = 0; j < topics; j++) {
            if (!(scoring && ((used & flags) >> j & 1))) continue;
            unsigned r = i * topics + j;
            for (unsigned k = 0; k < 4; k++) {
                unsigned w = (ROWS + r * 64 + 24) / 8 + k;
                expected[w] = (snap && r < k + j + 1) ? 0 : state[w] - (k + j + 1) * unit;
            }
        }
    }
    return test_score_decay(state) == 0 && !memcmp(expected, state, sizeof state);
}

int main(void) {
    unsigned count = 0;
    for (unsigned n = 0; n <= 3; n++)
    for (unsigned m = 0; m <= 3; m++)
    for (unsigned l = 0; l < (1u << n); l++)
    for (unsigned u = 0; u < (1u << m); u++)
    for (unsigned f = 0; f < (1u << m); f++)
    for (unsigned a = 0; a < 4; a++) {
        if (!check(n, m, l, u, f, a / 2, a % 2)) {
            fprintf(stderr, "score decay failed %u %u %u %u %u %u\n", n, m, l, u, f, a);
            return 1;
        }
        count++;
    }
    printf("PASS %u score-decay cases\n", count);
    return 0;
}
