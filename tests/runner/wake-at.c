#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern uint64_t test_wake_at(uint64_t *, const uint64_t *);

int main(void) {
    const uint64_t times[] = {0, 1, 127, 128, INT64_MAX, UINT64_C(1) << 63,
                              UINT64_MAX - 1, UINT64_MAX};
    const uint64_t guard = UINT64_C(0x938d673da4bc9e17);
    for (unsigned old = 0; old < sizeof(times) / sizeof(times[0]); ++old) {
        for (unsigned next = 0; next < sizeof(times) / sizeof(times[0]); ++next) {
            uint64_t words[] = {guard, times[old], guard, times[next], guard};
            if (test_wake_at(&words[1], &words[3]) != 0 ||
                words[1] != (old < next ? times[old] : times[next]) ||
                words[3] != times[next] ||
                words[0] != guard || words[2] != guard || words[4] != guard) {
                fputs("wake deadline or frame mismatch\n", stderr);
                return EXIT_FAILURE;
            }
        }
    }
    puts("wake deadline pointer ABI vectors passed");
}
