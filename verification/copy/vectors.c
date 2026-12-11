#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct copy_job {
    uint64_t mode;
    uint64_t source_extent;
    uint64_t state_extent;
    uint64_t source_offset;
    uint64_t destination_offset;
    uint64_t count;
};

_Static_assert(sizeof(struct copy_job) == 48, "copy job layout");
extern uint64_t test_libp2p_copy(const struct copy_job *, const uint8_t *, uint8_t *);

static unsigned cases;

static int check(struct copy_job job, uint64_t expected_status) {
    _Alignas(8) uint8_t source[64], state[64];
    uint8_t original_source[64], original_state[64], expected_state[64];
    struct copy_job original_job = job;
    for (unsigned i = 0; i < sizeof state; ++i) {
        source[i] = (uint8_t)(i * 53 + 11);
        state[i] = (uint8_t)(i * 17 + 7);
    }
    memcpy(original_source, source, sizeof source);
    memcpy(original_state, state, sizeof state);
    memcpy(expected_state, state, sizeof state);
    if (expected_status == 0) {
        const uint8_t *snapshot = job.mode == 0 ? original_source : original_state;
        memcpy(expected_state + job.destination_offset, snapshot + job.source_offset, job.count);
    }
    uint64_t result = test_libp2p_copy(&job, source, state);
    ++cases;
    if (result != expected_status || memcmp(state, expected_state, sizeof state) ||
        memcmp(source, original_source, sizeof source) || memcmp(&job, &original_job, sizeof job)) {
        fprintf(stderr, "copy vector %u: mode=%" PRIu64 " src=%" PRIu64
                " dst=%" PRIu64 " count=%" PRIu64 " status=%" PRIu64 " expected=%" PRIu64 "\n",
                cases, job.mode, job.source_offset, job.destination_offset, job.count,
                result, expected_status);
        return 1;
    }
    return 0;
}

int main(void) {
    for (uint64_t src = 0; src != 9; ++src) {
        for (uint64_t dst = 0; dst != 9; ++dst) {
            for (uint64_t count = 0; count != 34; ++count) {
                const struct copy_job external = {0, 64, 64, src, dst, count};
                const struct copy_job same = {1, 0, 64, src, dst, count};
                const uint64_t status = dst <= src || src + count <= dst ? 0 : 6;
                if (check(external, 0) || check(same, status)) {
                    return 1;
                }
            }
        }
    }
    const struct {
        struct copy_job job;
        uint64_t status;
    } boundary[] = {
        {{0, 0, 0, 0, 0, 0}, 0},
        {{1, 0, 64, 64, 64, 0}, 0},
        {{0, 64, 64, 64, 64, 0}, 0},
        {{0, 64, 64, 0, 0, 64}, 0},
        {{1, 0, 64, 0, 0, 64}, 0},
        {{0, 64, 64, 64, 0, 1}, 1},
        {{0, 64, 64, 0, 64, 1}, 1},
        {{0, 64, 64, 65, 0, 0}, 1},
        {{0, 64, 64, 0, 65, 0}, 1},
        {{0, 64, 64, 0, 0, UINT64_MAX}, 1},
        {{0, 64, 64, UINT64_MAX, 0, 0}, 1},
        {{1, 0, 64, 64, 0, 1}, 1},
        {{1, 1, 64, 0, 0, 1}, 6},
        {{2, 64, 64, 0, 0, 1}, 6},
        {{UINT64_MAX, 64, 64, 0, 0, 1}, 6},
    };
    for (unsigned i = 0; i < sizeof boundary / sizeof boundary[0]; ++i) {
        if (check(boundary[i].job, boundary[i].status)) {
            return 1;
        }
    }
    printf("Copy: %u vectors matched\n", cases);
    return 0;
}
