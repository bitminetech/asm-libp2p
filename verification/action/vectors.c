#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_action(void *, const uint64_t *);

int main(void) {
    const uint64_t lengths[] = {16,24,32,40,48,56,64,72,256,1024,UINT64_MAX-7};
    const uint64_t rooms[] = {0,1,15,16,31,32,55,56,63,64,1023,1024,1025};
    unsigned cases = 0;
    for (unsigned i = 0; i < sizeof lengths / sizeof *lengths; ++i)
    for (unsigned offset = 24; offset <= 64; offset += 8)
    for (unsigned count = 0; count <= 128; count += 32)
    for (unsigned j = 0; j < sizeof rooms / sizeof *rooms; ++j) {
        uint64_t list[177], want[177];
        uint64_t length = lengths[i], kind = (i+j)%6+1, cursor = offset+count;
        uint64_t req[] = {length,kind};
        memset(list, 0xa5, sizeof list);
        list[1] = cursor + rooms[j];
        list[2] = offset;
        list[3] = count;
        memcpy(want, list, sizeof want);
        if (length <= rooms[j]) {
            want[3] += length;
            uint64_t *record = want + 1 + cursor / 8;
            memset(record, 0, length);
            record[0] = length;
            record[1] = kind;
        }
        uint64_t status = test_action(list+1, req);
        if (status != (length > rooms[j]) || memcmp(list, want, sizeof list) ||
            req[0] != length || req[1] != kind) {
            fprintf(stderr, "action case %u failed\n", cases);
            return 1;
        }
        ++cases;
    }
    printf("action passed %u cases\n", cases);
    return 0;
}
