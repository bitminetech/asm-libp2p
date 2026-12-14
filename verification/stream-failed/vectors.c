#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_stream_failed(void *, const uint64_t *);

int main(void) {
    const uint64_t salts[] = {0,1,41,UINT64_C(1)<<63};
    const uint64_t rooms[] = {0,1,7,8,15,16,24,31,32,33,127};
    unsigned cases = 0;
    for (unsigned i = 0; i < sizeof salts / sizeof *salts; ++i)
    for (unsigned offset = 24; offset <= 64; offset += 8)
    for (unsigned count = 0; count <= 128; count += 32)
    for (unsigned j = 0; j < sizeof rooms / sizeof *rooms; ++j) {
        uint64_t list[50], want[50], cursor = offset+count;
        uint64_t tag = UINT64_MAX - (offset*3+count+j+salts[i]);
        uint64_t reason = j%2 ? 0 : UINT64_MAX-count;
        uint64_t request[] = {12,tag,reason};
        for (size_t k = 0; k < 50; ++k) list[k] = 41*k+17;
        list[1] = cursor + rooms[j];
        list[2] = offset;
        list[3] = count;
        memcpy(want, list, sizeof list);
        if (32 <= rooms[j]) {
            want[3] += 32;
            uint64_t record[] = {32,12,tag,reason};
            memcpy(want + 1 + cursor/8, record, sizeof record);
        }
        uint64_t status = test_stream_failed(list+1, request);
        if (status != (32 > rooms[j]) || memcmp(list, want, sizeof list) ||
            request[0] != 12 || request[1] != tag || request[2] != reason) {
            fprintf(stderr, "stream failure case %u failed\n", cases);
            return 1;
        }
        ++cases;
    }
    printf("stream failure passed %u cases\n", cases);
    return 0;
}
