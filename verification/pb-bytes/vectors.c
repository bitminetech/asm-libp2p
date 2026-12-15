#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32) && defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#else
#define ASM_ABI
#endif

extern uint64_t ASM_ABI test_pb_bytes(const uint64_t *, const uint8_t *, uint8_t *, uint64_t *);

static size_t encode(uint8_t *p, uint64_t x) {
    size_t n = 0;
    do {
        uint8_t digit = x & 127;
        x >>= 7;
        p[n++] = digit | (x ? 128 : 0);
    } while (x);
    return n;
}

static int check(uint64_t field, size_t n, size_t src, size_t dst) {
    _Alignas(8) uint8_t input[16408], saved[16408], output[16432], expected[16432];
    uint64_t request[] = {field,n,src,dst}, original[4];
    uint64_t result[] = {17,UINT64_MAX,29};
    memset(input,0xa3,sizeof(input));
    for (size_t i=0; i<n; ++i) input[8+src+i] = (uint8_t)(field+37*i+n);
    memcpy(saved,input,sizeof(input));
    memcpy(original,request,sizeof(request));
    memset(output,0xcd,sizeof(output));
    memcpy(expected,output,sizeof(output));
    uint8_t *p = expected+8+dst;
    size_t used = encode(p,field*8+2);
    used += encode(p+used,n);
    memcpy(p+used,input+8+src,n);
    uint64_t rc = test_pb_bytes(request,input+8,output+8,result+1);
    return !rc && result[0]==17 && result[1]==used+n && result[2]==29 &&
           !memcmp(original,request,sizeof(request)) && !memcmp(saved,input,sizeof(input)) &&
           !memcmp(output,expected,sizeof(output));
}

int main(void) {
    const uint64_t fields[] = {0,1,2,15,16,2047,2048,(1ULL<<29)-1,1ULL<<60,
        (1ULL<<61)-1,1ULL<<61,UINT64_MAX};
    const size_t sizes[] = {0,1,2,7,8,9,31,32,33,127,128,129,255,256,513,16383,16384};
    unsigned runs = 0;
    for (size_t i=0; i<sizeof(fields)/sizeof(*fields); ++i)
        for (size_t j=0; j<sizeof(sizes)/sizeof(*sizes); ++j)
            for (size_t s=0; s<8; ++s)
                for (size_t d=0; d<8; ++d) {
                    if (!check(fields[i],sizes[j],s,d)) {
                        fprintf(stderr,"pb-bytes failure field=%llu length=%zu src=%zu dst=%zu\n",
                                (unsigned long long)fields[i],sizes[j],s,d);
                        return 1;
                    }
                    ++runs;
                }
    printf("pb-bytes: %u cases passed\n",runs);
    return 0;
}
