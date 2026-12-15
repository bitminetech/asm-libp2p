#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_conn_out(void *, const void *, const uint64_t *);

enum { CAP = 768, SIZE = 1680, BODY = 160, USED = 152, RAW = 1624, FLAGS = 8 };
static int check(unsigned n, unsigned skip, unsigned transport, unsigned used) {
    uint64_t record[SIZE / 8 + 2], expected[SIZE / 8 + 2], data[18], previous[18];
    uint64_t slice[] = {n, skip};
    unsigned char *input = (unsigned char *)data;
    unsigned prefix = n < 128 ? 1 : 2;
    unsigned next = used + n + prefix;
    memset(record, 0x9d, sizeof record);
    for (unsigned i = 0; i < sizeof data; ++i) input[i] = (unsigned char)(i * 39 + n);
    if (n) input[skip + n - 1] = 10;
    memcpy(previous, data, sizeof data);
    uint64_t *c = record + 1;
    c[FLAGS / 8] = (UINT64_MAX ^ 64) | (transport * 64);
    c[USED / 8] = used;
    c[RAW / 8] = transport ? used / 2 : used;
    memcpy(expected, record, sizeof record);
    uint64_t *out = expected + 1;
    if (next <= CAP) {
        out[USED / 8] = next;
        if (!transport) out[RAW / 8] = next;
        unsigned char *dest = (unsigned char *)out + BODY + used;
        dest[0] = (unsigned char)n;
        if (prefix == 2) dest[1] = 1;
        memcpy(dest + prefix, input + skip, n);
    }
    uint64_t status = test_conn_out(c, data, slice);
    if (status != (next > CAP) || memcmp(record, expected, sizeof record) ||
        memcmp(data, previous, sizeof data) || slice[0] != n || slice[1] != skip) {
        fprintf(stderr, "connection output mismatch n=%u skip=%u transport=%u used=%u\n",
                n, skip, transport, used);
        return 1;
    }
    return 0;
}

int main(void) {
    unsigned cases = 0;
    for (unsigned n = 0; n <= 134; ++n) {
        unsigned fit = CAP - n - (n < 128 ? 1 : 2);
        unsigned sizes[] = {0, 1, fit - 1, fit, fit + 1, CAP};
        for (unsigned skip = 0; skip < 8; ++skip)
            for (unsigned transport = 0; transport < 2; ++transport)
                for (unsigned i = 0; i < sizeof sizes / sizeof sizes[0]; ++i) {
                    if (check(n, skip, transport, sizes[i])) return 1;
                    ++cases;
                }
    }
    printf("connection output passed %u cases\n", cases);
    return 0;
}
