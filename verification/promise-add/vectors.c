#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_promise_add(const uint64_t *, void *);

static uint64_t table[1024 * 7 + 2], want[1024 * 7 + 2];

int main(void) {
    unsigned cases = 0;
    for (unsigned slot = 0; slot <= 1024; ++slot) {
        for (unsigned mode = 0; mode < 4; ++mode) {
            const unsigned n = mode == 0 ? 1 : mode == 1 ? 32 : 1 + (slot + mode) % 32;
            uint64_t request[8] = {slot % 128, mode == 3 ? UINT64_MAX - 8 : 31 + slot, n, 0, 0, 0, 0, 11};
            for (unsigned j = 0; j < n; ++j)
                ((uint8_t *)(request + 3))[j] = (uint8_t)(j * 29 + slot);
            uint64_t before[8];
            memcpy(before, request, sizeof before);
            memset(table, 0x95, sizeof table);
            for (unsigned j = 0; j < 1024; ++j) {
                table[1 + 7*j] = j == slot || (j > slot && mode == 2) ? UINT64_MAX : j;
                table[3 + 7*j] = 32;
            }
            memcpy(want, table, sizeof table);
            if (slot < 1024) {
                memcpy(want + 1 + 7*slot, request, 56);
                want[2 + 7*slot] += request[7];
            }
            if (test_promise_add(request, table + 1) ||
                memcmp(before, request, sizeof before) || memcmp(table, want, sizeof table)) {
                fprintf(stderr, "promise insertion failed for slot %u mode %u\n", slot, mode);
                return 1;
            }
            ++cases;
        }
    }
    printf("promise insertion passed %u cases\n", cases);
    return cases == 4100 ? 0 : 1;
}
