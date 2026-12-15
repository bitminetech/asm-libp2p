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

extern CORE_ABI uint64_t test_conn_propose_muxer(uint64_t *, const void *, const uint64_t *);

int main(void)
{
    static const _Alignas(8) unsigned char proposals[2][40] = {
        "\023/multistream/1.0.0\n\015/yamux/1.0.0\n",
        "\023/multistream/1.0.0\n\015/mplex/6.7.0\n"
    };
    unsigned cases = 0;
    for (unsigned used = 0; used <= 768; ++used)
    for (unsigned m = 1; m <= 3; ++m)
    for (unsigned i = 0; i < 8; ++i) {
        uint64_t conn[212], expected[212], muxers = m;
        uint64_t flags = 64 | (i & 1 ? 128 : 0) | (i & 2 ? 16 : 0) |
                         (i & 4 ? UINT64_C(0xf00d000000000002) : 0);
        memset(conn, 0xa5, sizeof conn);
        conn[2] = flags;
        conn[20] = used;
        conn[204] = used / 2;
        memcpy(expected, conn, sizeof conn);
        if (used <= 734) {
            expected[2] |= 16 | (m & 1 ? 0 : 128);
            expected[20] += 34;
            memcpy((unsigned char *)(expected+21)+used, proposals[(expected[2] >> 7) & 1], 34);
        }
        if (test_conn_propose_muxer(conn+1, proposals, &muxers) != (used > 734) ||
            memcmp(conn, expected, sizeof conn) || muxers != m) {
            fprintf(stderr, "mux proposal mismatch at %u/%u/%u\n", used, m, i);
            return 1;
        }
        ++cases;
    }
    printf("PASS conn-propose-muxer %u cases\n", cases);
    return 0;
}
