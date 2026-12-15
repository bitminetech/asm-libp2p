#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_promise_keep(const uint64_t *, void *);

static uint64_t table[1024 * 7 + 2], want[1024 * 7 + 2];

int main(void) {
    unsigned cases = 0;
    for (unsigned slot = 0; slot < 1024; ++slot) {
        for (unsigned mode = 0; mode < 4; ++mode) {
            const unsigned n = slot % 32 + 1;
            uint64_t msg[5], before[5];
            memset(msg, 0xaa, sizeof msg);
            msg[0] = n;
            for (unsigned j = 0; j < n; ++j)
                ((uint8_t *)(msg + 1))[j] = (uint8_t)(j * 37 + slot);
            memcpy(before, msg, sizeof msg);
            memset(table, 0x95, sizeof table);
            for (unsigned j = 0; j < 1024; ++j) {
                uint64_t *row = table + 1 + j * 7;
                row[0] = (j != slot && (j % 4 == 0 || mode == 0)) ? UINT64_MAX : j;
                if (row[0] == UINT64_MAX) continue;
                row[2] = j != slot && (j % 4 == 1 || mode == 1) ? 33 - n : n;
                memcpy(row + 3, msg + 1, n);
                if ((j == slot && mode == 3) || (j != slot && j % 4 == 2))
                    ((uint8_t *)(row + 3))[(j + slot / 32) % n] ^= 1;
            }
            memcpy(want, table, sizeof table);
            for (unsigned j = 0; j < 1024; ++j) {
                uint64_t *row = want + 1 + j * 7;
                if (row[0] != UINT64_MAX && row[2] == n && memcmp(row + 3, msg + 1, n) == 0)
                    row[0] = UINT64_MAX;
            }
            if (test_promise_keep(msg, table + 1) ||
                memcmp(before, msg, sizeof before) || memcmp(table, want, sizeof table)) {
                fprintf(stderr, "promise cleanup failed for slot %u mode %u\n", slot, mode);
                return 1;
            }
            ++cases;
        }
    }
    printf("promise cleanup passed %u cases\n", cases);
    return cases == 4096 ? 0 : 1;
}
