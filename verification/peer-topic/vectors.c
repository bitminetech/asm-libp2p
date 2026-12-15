#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

extern CORE_ABI uint64_t test_peer_topic(uint64_t *, const uint64_t *, const uint64_t *);

int main(void) {
    unsigned cases = 0;
    for (unsigned n = 0; n <= 256; ++n) {
        for (unsigned flag = 0; flag != 2; ++flag) {
            for (unsigned room = 0; room <= 304; ++room) {
                uint64_t a[52], expected[52], topic[57], save[57];
                uint64_t token = UINT64_C(0x80000001fffffff0) + n;
                uint64_t req[2] = {token, flag};
                unsigned start = 24 + 8 * (n % 4), count = 8 * (room % 5);
                unsigned size = 40 + ((n + 7) & ~7u);
                memset(a, 0x5b, sizeof(a));
                memset(topic, 0xdd, sizeof(topic));
                a[0] = start + count + room;
                a[1] = start;
                a[2] = count;
                topic[2] = n;
                for (unsigned j = 0; j < n; ++j)
                    ((unsigned char *)(topic+4))[j] = (unsigned char)(j * 31 + n);
                memcpy(expected, a, sizeof(a));
                memcpy(save, topic, sizeof(topic));
                if (room >= size) {
                    uint64_t *dest = expected + (start + count) / 8;
                    expected[2] += size;
                    dest[0] = size;
                    dest[1] = 19;
                    dest[2] = token;
                    dest[3] = flag;
                    dest[4] = n;
                    memset(dest + 5, 0, size - 40);
                    memcpy(dest + 5, topic + 4, n);
                }
                if (test_peer_topic(a, topic, req) != (room < size) ||
                    memcmp(a, expected, sizeof(a)) || memcmp(topic, save, sizeof(topic)) ||
                    req[0] != token || req[1] != flag) {
                    fprintf(stderr, "peer-topic n=%u flag=%u room=%u\n", n, flag, room);
                    return 1;
                }
                ++cases;
            }
        }
    }
    printf("peer-topic: %u cases passed\n", cases);
    return 0;
}
