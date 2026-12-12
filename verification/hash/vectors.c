#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE __attribute__((sysv_abi))
#else
#define CORE
#endif

extern uint64_t CORE test_libp2p_hash(const unsigned char *, const uint64_t *, uint64_t *);

enum { capacity = 257 };
static const uint64_t canary = UINT64_C(0xe731851a9feab272);
static unsigned tested;

static uint64_t fnv1a(const unsigned char *input, uint64_t count)
{
    uint64_t hash = UINT64_C(0xcbf29ce484222325);
    for (uint64_t i = 0; i < count; ++i)
        hash = (hash ^ input[i]) * UINT64_C(0x100000001b3);
    return hash;
}

static int check(unsigned char input[capacity], uint64_t count, uint64_t expected)
{
    uint64_t result[3] = {canary, ~expected, canary};
    uint64_t input_count = count;
    unsigned char snapshot[capacity];
    memcpy(snapshot, input, sizeof snapshot);
    const uint64_t status = test_libp2p_hash(input, &input_count, result + 1);
    ++tested;
    if (status || input_count != count || result[1] != expected ||
        result[0] != canary || result[2] != canary || memcmp(input, snapshot, sizeof snapshot)) {
        fprintf(stderr, "FNV-1a-64 vector %u failed at length %llu\n",
                tested, (unsigned long long)count);
        return 1;
    }
    return 0;
}

int main(void)
{
    _Alignas(8) unsigned char input[capacity] = "";
    if (check(input, 0, UINT64_C(0xcbf29ce484222325)))
        return 1;
    memcpy(input, "a", 1);
    if (check(input, 1, UINT64_C(0xaf63dc4c8601ec8c)))
        return 1;
    memcpy(input, "foobar", 6);
    if (check(input, 6, UINT64_C(0x85944171f73967e8)))
        return 1;

    for (unsigned pattern = 0; pattern < 4; ++pattern) {
        for (unsigned i = 0; i < capacity; ++i)
            input[i] = (unsigned char)(pattern == 0 ? 0 : pattern == 1 ? 255 : i + 53 * pattern);
        for (uint64_t count = 0; count <= capacity; ++count)
            if (check(input, count, fnv1a(input, count)))
                return 1;
    }
    for (unsigned byte = 0; byte < 256; ++byte) {
        input[0] = (unsigned char)byte;
        if (check(input, 1, fnv1a(input, 1)))
            return 1;
    }
    printf("FNV-1a-64 direct vectors: %u passed\n", tested);
    return 0;
}
