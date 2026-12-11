#include <stdint.h>
#include <stdio.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_conn_live(const uint64_t *phase, uint64_t *live);

int main(void)
{
    static const struct { uint64_t phase; uint64_t live; } vectors[] = {
        {0, 0}, {1, 0}, {2, 0}, {3, 1}, {4, 1}, {5, 1}, {6, 1},
        {7, 0}, {8, 0}, {UINT64_C(0x80000000), 0}, {UINT64_C(0xffffffff), 0},
        {UINT64_C(0x100000003), 0}, {UINT64_MAX, 0},
    };
    const uint64_t canary = UINT64_C(0x8172635445362718);
    for (size_t i = 0; i < sizeof(vectors) / sizeof(vectors[0]); ++i) {
        uint64_t phase[3] = {canary, vectors[i].phase, canary};
        uint64_t live[3] = {canary, UINT64_MAX, canary};
        if (test_conn_live(&phase[1], &live[1]) != 0 ||
            live[0] != canary || live[1] != vectors[i].live || live[2] != canary ||
            phase[0] != canary || phase[1] != vectors[i].phase || phase[2] != canary) {
            fprintf(stderr, "connection phase vector %zu failed\n", i);
            return 1;
        }
    }
    puts("connection phase pointer ABI vectors passed");
    return 0;
}
