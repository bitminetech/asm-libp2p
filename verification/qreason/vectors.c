#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>

#if defined(_WIN32) && defined(__x86_64__)
#define CORE_ABI __attribute__((sysv_abi))
#else
#define CORE_ABI
#endif

CORE_ABI uint64_t test_qreason(const uint64_t *input, uint64_t *output);

static uint64_t expected(uint64_t value)
{
    switch (value) {
    case 4: return 1;
    case 6: return 3;
    case 8: return 4;
    default: return 2;
    }
}

static int check(uint64_t input)
{
    uint64_t input_words[] = {UINT64_C(0x55), input, UINT64_C(0xaa)};
    uint64_t output_words[] = {UINT64_C(0x33), UINT64_MAX, UINT64_C(0xcc)};
    const uint64_t result = expected(input);
    uint64_t status = test_qreason(&input_words[1], &output_words[1]);
    if (status || input_words[0] != 0x55 || input_words[1] != input || input_words[2] != 0xaa ||
        output_words[0] != 0x33 || output_words[1] != result || output_words[2] != 0xcc) {
        fprintf(stderr, "qreason input=%" PRIx64 " result=%" PRIu64 " expected=%" PRIu64
                " status=%" PRIu64 "\n", input, output_words[1], result, status);
        return 1;
    }
    return 0;
}

int main(void)
{
    for (uint64_t word = 0; word < 65536; ++word)
        if (check(word))
            return 1;
    for (unsigned int bit = 4; bit < 64; ++bit) {
        const uint64_t high = UINT64_C(1) << bit;
        if (check(high | 4) || check(high | 6) || check(high | 8))
            return 1;
    }
    if (check(UINT64_MAX) || check(UINT64_MAX - 1))
        return 1;
    puts("qreason: 65718 pointer ABI enum vectors passed");
    return 0;
}
