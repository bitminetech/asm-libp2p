#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

struct job {
    uint64_t extent;
    uint64_t offset;
    uint64_t count;
};

extern uint64_t test_libp2p_zero(const struct job *job, uint8_t *state);

static int check(struct job job) {
    _Alignas(8) uint8_t bytes[80];
    const struct job before = job;
    for (unsigned i = 0; i < sizeof bytes; ++i) {
        bytes[i] = (uint8_t)(i + 1);
    }
    const uint64_t fit = job.offset <= job.extent && job.count <= job.extent - job.offset;
    const uint64_t status = test_libp2p_zero(&job, bytes + 8);
    if (status != !fit || job.extent != before.extent ||
        job.offset != before.offset || job.count != before.count) {
        return 1;
    }
    for (unsigned i = 0; i < sizeof bytes; ++i) {
        const unsigned selected = fit && i >= 8 && i - 8 >= before.offset &&
                                  i - 8 - before.offset < before.count;
        if (bytes[i] != (selected ? 0 : i + 1)) {
            return 1;
        }
    }
    return 0;
}

int main(void) {
    unsigned cases = 0;
    for (unsigned extent = 0; extent <= 64; ++extent) {
        for (unsigned offset = 0; offset <= extent + 1; ++offset) {
            for (unsigned count = 0; count <= 65; ++count) {
                if (check((struct job){extent, offset, count})) {
                    fprintf(stderr, "Wrong result for (%u, %u, %u)\n", extent, offset, count);
                    return 1;
                }
                ++cases;
            }
        }
    }
    const struct job boundaries[] = {
        {0, UINT64_MAX, 0},
        {64, 64, 0},
        {64, 64, 1},
        {64, 1, UINT64_MAX},
        {64, UINT64_MAX, 9},
    };
    for (unsigned i = 0; i < sizeof boundaries / sizeof boundaries[0]; ++i) {
        if (check(boundaries[i])) {
            fprintf(stderr, "Wrong result for boundary %u\n", i);
            return 1;
        }
        ++cases;
    }
    printf("Zero: %u vectors matched\n", cases);
    return 0;
}
