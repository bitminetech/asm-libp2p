#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_libp2p_backoff_secs(const uint64_t *, uint64_t *);

static int check(uint64_t milliseconds)
{
    uint64_t input = milliseconds;
    uint64_t output[] = {UINT64_MAX, UINT64_MAX, UINT64_MAX};
    const uint64_t expected = ((unsigned __int128)milliseconds + 999) / 1000;
    const uint64_t status = test_libp2p_backoff_secs(&input, &output[1]);
    if (status || input != milliseconds || output[1] != expected ||
        output[0] != UINT64_MAX || output[2] != UINT64_MAX) {
        fprintf(stderr, "ms=%" PRIu64 ": status=%" PRIu64 ", got=%" PRIu64
                ", expected=%" PRIu64 "\n", milliseconds, status, output[1], expected);
        return 1;
    }
    return 0;
}

int main(void)
{
    uint64_t sample = UINT64_C(0x4ca4208246eb695e);
    for (uint64_t i = 0; i < 4000; ++i) {
        sample ^= sample << 13;
        sample ^= sample >> 7;
        sample ^= sample << 17;
        if (check(i) || check(UINT64_MAX - i) || check(sample))
            return 1;
    }
    puts("backoff_secs: 12000 full-width, output and frame vectors passed");
    return 0;
}
