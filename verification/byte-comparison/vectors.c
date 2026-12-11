#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct job {
    uint64_t left_extent;
    uint64_t left_offset;
    uint64_t right_extent;
    uint64_t right_offset;
    uint64_t left_length;
    uint64_t right_length;
};

extern uint64_t test_libp2p_compare(const struct job *job, const uint8_t *left,
                                const uint8_t *right, uint64_t *result);

static int check(const struct job *job, const uint8_t *left, const uint8_t *right) {
    const uint64_t sentinel = UINT64_C(0x9786a3d5402debc1);
    struct job saved = *job;
    uint8_t left_before[64], right_before[64];
    uint64_t output[3] = {sentinel, sentinel, sentinel};
    const int valid = job->left_offset <= job->left_extent &&
        job->left_length <= job->left_extent - job->left_offset &&
        job->right_offset <= job->right_extent &&
        job->right_length <= job->right_extent - job->right_offset;
    const uint64_t match = valid
        ? (uint64_t)(job->left_length == job->right_length &&
                     memcmp(left + job->left_offset, right + job->right_offset, job->left_length) == 0)
        : sentinel;
    memcpy(left_before, left, sizeof left_before);
    memcpy(right_before, right, sizeof right_before);
    const uint64_t status = test_libp2p_compare(job, left, right, &output[1]);
    return status != (uint64_t)!valid || output[1] != match ||
        output[0] != sentinel || output[2] != sentinel ||
        memcmp(&saved, job, sizeof saved) ||
        memcmp(left_before, left, sizeof left_before) ||
        memcmp(right_before, right, sizeof right_before);
}

int main(void) {
    _Alignas(8) uint8_t left[64 + 8], right[64];
    unsigned cases = 0;
    for (unsigned i = 0; i < sizeof left; ++i) {
        left[i] = (uint8_t)(i * 19 + 3);
    }
    for (unsigned lo = 0; lo <= 8; ++lo) {
        for (unsigned ro = 0; ro <= 8; ++ro) {
            for (unsigned n = 0; n <= 56; ++n) {
                const struct job job = {64, lo, 64, ro, n, n};
                memset(right, 0, sizeof right);
                memcpy(right + ro, left + lo, n);
                if (check(&job, left, right) || check(&job, left, left + 8)) {
                    return 1;
                }
                cases += 2;
                for (unsigned rn = 0; rn <= 56; ++rn) {
                    if (rn != n) {
                        const struct job mismatch = {64, lo, 64, ro, n, rn};
                        if (check(&mismatch, left, right)) {
                            return 1;
                        }
                        ++cases;
                    }
                }
                for (unsigned mismatch = 0; mismatch < n; ++mismatch) {
                    right[ro + mismatch] ^= 0x80;
                    if (check(&job, left, right)) {
                        return 1;
                    }
                    right[ro + mismatch] ^= 0x80;
                    ++cases;
                }
            }
        }
    }
    const struct job boundaries[] = {
        {0, 0, 0, 0, 0, 0}, {0, 0, 0, 0, 1, 0}, {0, 1, 0, 0, 0, 0},
        {0, 0, 0, 1, 0, 0}, {64, 64, 64, 64, 0, 0}, {64, 64, 64, 64, 1, 1},
        {64, UINT64_MAX, 64, 0, 0, 1}, {64, 0, 64, UINT64_MAX, 1, 0},
        {64, 1, 64, 2, UINT64_MAX, 0}, {64, 1, 64, 2, 0, UINT64_MAX},
        {64, 0, 2, 1, 2, 2}, {2, 1, 64, 0, 2, 2},
        {64, 0, 2, 1, 1, 2}, {2, 1, 64, 0, 2, 1}, {64, 63, 64, 62, 1, 2},
    };
    for (unsigned i = 0; i < sizeof boundaries / sizeof boundaries[0]; ++i) {
        if (check(&boundaries[i], left, right)) {
            return 1;
        }
        ++cases;
    }
    printf("ByteComparison: %u vectors matched\n", cases);
    return 0;
}
