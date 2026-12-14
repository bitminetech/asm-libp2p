#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_conn_pending(const void *, const uint64_t *, uint64_t *);

enum { SLOTS = 17, STRIDE = 368/8, TABLE = 4096/8, TOTAL = TABLE + STRIDE * SLOTS };
int main(void) {
    uint64_t state[TOTAL], saved[TOTAL];
    unsigned cases = 0;
    for (unsigned n = 0; n <= SLOTS; ++n)
    for (unsigned hit = 0; hit <= n; ++hit)
    for (unsigned mode = 0; mode < 16; ++mode)
    for (unsigned yamux = 0; yamux < 2; ++yamux)
    for (unsigned ctrl = 0; ctrl < 3; ++ctrl) {
        uint64_t *conn = &state[2008/8];
        memset(state, 0xa5, sizeof state);
        state[1312/8] = TABLE*8;
        state[1320/8] = SLOTS;
        conn[8/8] = (UINT64_MAX - 2) | (yamux * 2);
        conn[1496/8] = ctrl == 1;
        conn[1632/8] = ctrl == 2;
        uint64_t first = UINT64_MAX;
        unsigned want = ctrl != 0;
        for (unsigned k = n; k > 0; --k) {
            unsigned i = k-1, slot = (i*5 + n*7) % SLOTS;
            uint64_t *p = &state[TABLE + slot*STRIDE];
            unsigned m = i == hit ? mode : (i & 1 ? 6 : 0);
            uint64_t flags = m < 6 && m ? (UINT64_C(1) << m) : m == 6 ? 24 : m == 7 ? 256 : 0;
            flags |= UINT64_C(0x80000000000000c1);
            uint64_t recv = m == 8 ? 65536 : m == 9 ? UINT64_MAX : 65535;
            uint64_t queue = m >= 10 && m < 15 ? m - 10 : UINT64_MAX;
            uint64_t window = m == 11 || m == 15 ? UINT64_MAX : m == 12;
            p[24/8] = flags;
            p[64/8] = window;
            p[80/8] = recv;
            p[88/8] = queue;
            p[112/8] = first;
            first = slot;
            if ((flags & 294) || (flags & 24) == 8 || recv >= 65536 ||
                    (queue != UINT64_MAX && (!yamux || window))) want = 1;
        }
        conn[1520/8] = first;
        uint64_t answer[] = {0x1111,UINT64_MAX,0x2222};
        memcpy(saved,state,sizeof state);
        uint64_t status = test_conn_pending(state,conn,answer+1);
        if (status || memcmp(saved,state,sizeof state) || answer[0] != 0x1111 ||
                answer[1] != want || answer[2] != 0x2222) {
            fprintf(stderr,"pending case %u failed\n",cases);
            return 1;
        }
        ++cases;
    }
    printf("pending passed %u cases\n",cases);
    return 0;
}
