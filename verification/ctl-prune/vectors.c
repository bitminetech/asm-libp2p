#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(__x86_64__)
#define CALL __attribute__((sysv_abi))
#else
#define CALL
#endif

extern CALL uint64_t test_ctl_prune(const void *, const uint64_t *, uint64_t *, uint64_t *);

struct vector {
    unsigned length, index, delay;
    unsigned char data[560];
};

#define V(length, index, delay, ...) {length, index, delay, {__VA_ARGS__}},
static const struct vector cases[] = {
#include "cases.inc"
};
#undef V

static int check(const struct vector *v, unsigned mode) {
    const unsigned count = mode == 7 ? 0 : 6;
    const uint64_t now = mode == 6 ? UINT64_MAX - 31 : 8192;
    const unsigned joined = mode != 1;
    const unsigned scoring = mode != 2;
    const uint64_t prior = mode == 3 ? UINT64_MAX : mode == 4 ? now + v->delay : 5;
    uint64_t request[] = {mode,v->length,count,7123,now,scoring}, header[6];
    uint64_t input[72], backup[72], topics[6][57], cells[6][8], expected[6][57], after[6][8];
    memset(input,0xa5,sizeof input);
    memcpy((unsigned char *)input+mode,v->data,v->length);
    memcpy(backup,input,sizeof input);
    memcpy(header,request,sizeof header);
    memset(topics,0,sizeof topics);
    memset(cells,0,sizeof cells);
    for (unsigned i = 0; i < 6; ++i) {
        uint64_t *t = topics[i];
        unsigned char *name = (unsigned char *)&t[4];
        t[0] = i != 0;
        t[1] = mode == 5 ? 0 : 2;
        t[2] = i == 3 ? 256 : i == 4 ? 0 : 3;
        for (unsigned j = 0; j < t[2]; ++j)
            name[j] = i == 3 ? j : j == 0 ? 97 : j == 1 ? 0 : i == 1 ? 99 : 98;
        t[3] = UINT64_C(0xcbf29ce484222325);
        for (unsigned j = 0; j < t[2]; ++j)
            t[3] = (t[3] ^ name[j]) * UINT64_C(0x100000001b3);
        t[36] = 17;
        t[49] = UINT64_C(0x3ff0000000000000);
        cells[i][0] = joined ? 11 : 9;
        cells[i][2] = prior;
    }
    memcpy(expected,topics,sizeof expected);
    memcpy(after,cells,sizeof after);
    unsigned k = v->index;
    if (k < count) {
        if (joined) {
            after[k][0] = 9;
            expected[k][36] = 16;
            if (scoring && mode != 5) after[k][5] = UINT64_C(0x3ff0000000000000);
        }
        if (prior < now+v->delay) after[k][2] = now+v->delay;
    }
    if (test_ctl_prune(input,request,&topics[0][0],&cells[0][0])) return 1;
    if (memcmp(topics,expected,sizeof topics)) return 2;
    if (memcmp(cells,after,sizeof cells)) return 3;
    if (memcmp(input,backup,sizeof input) || memcmp(request,header,sizeof header)) return 4;
    return 0;
}

int main(void) {
    unsigned n = sizeof cases / sizeof cases[0];
    for (unsigned i = 0; i < n; ++i)
        for (unsigned mode = 0; mode < 8; ++mode) {
            int rc = check(&cases[i],mode);
            if (rc) {
                fprintf(stderr,"CtlPrune vector %u mode %u check %d failed\n",i,mode,rc);
                return rc;
            }
        }
    printf("PASS CtlPrune %u cases\n",8*n);
    return 0;
}
