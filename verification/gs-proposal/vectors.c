#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
__attribute__((sysv_abi))
#endif
extern unsigned test_gs_proposal(const uint64_t *, const uint64_t *, char *);

struct output_frame {
    uint64_t before;
    _Alignas(8) char bytes[16];
    uint64_t after;
};

static const char proposals[][16] = {
    "/meshsub/1.1.0\n", "/meshsub/1.2.0\n", "/meshsub/1.3.0\n"
};

static int vector(unsigned v12, unsigned v13, uint64_t index) {
    _Alignas(8) uint64_t config[87];
    uint64_t original[87];
    _Alignas(8) uint64_t input = index;
    struct output_frame frame = {UINT64_C(0xbadcafe), {0}, UINT64_C(0xdefaced)};
    for (size_t i = 0; i < 87; ++i)
        config[i] = index ^ (UINT64_C(0xa50f6d9e34571283) * (i + 1));
    config[80] = v12;
    config[86] = v13;
    memcpy(original, config, sizeof(config));
    memset(frame.bytes, 0x9c, sizeof(frame.bytes));

    unsigned expected = 0;
    if (v13 && index == 0)
        expected = 2;
    else if (v12 && index == v13)
        expected = 1;

    return test_gs_proposal(config, &input, frame.bytes) != 0 ||
           memcmp(config, original, sizeof(config)) || input != index ||
           frame.before != UINT64_C(0xbadcafe) || frame.after != UINT64_C(0xdefaced) ||
           memcmp(frame.bytes, proposals[expected], sizeof(frame.bytes));
}

int main(void) {
    unsigned cases = 0;
    uint64_t state = UINT64_C(0x4f377ce59b865d11);
    for (unsigned v12 = 0; v12 <= 1; ++v12) {
        for (unsigned v13 = 0; v13 <= v12; ++v13) {
            for (uint64_t i = 0; i < 1024; ++i) {
                if (vector(v12, v13, i) || vector(v12, v13, UINT64_MAX - i))
                    return 1;
                cases += 2;
            }
            for (unsigned bit = 0; bit < 64; ++bit) {
                uint64_t power = UINT64_C(1) << bit;
                if (vector(v12, v13, power - 1) || vector(v12, v13, power) ||
                    vector(v12, v13, power + 1))
                    return 1;
                cases += 3;
            }
            for (unsigned i = 0; i < 8192; ++i) {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                if (vector(v12, v13, state))
                    return 1;
                ++cases;
            }
        }
    }
    printf("gs-proposal: %u aligned configuration and proposal byte vectors passed\n", cases);
    return 0;
}
