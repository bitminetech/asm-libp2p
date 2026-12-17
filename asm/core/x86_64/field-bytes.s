/* The transfer initially contains offset, available count and wanted
 * field. On success the first two words become start and byte count. */
LOCAL_FUNCTION libp2p_field_bytes
    UNWIND_END_PROLOGUE
.include "pb-field.inc"
38: cmp     $1, %r10
    jne     42f
39: mov     %r11, %r9
    and     $7, %r9
    cmp     $2, %r9
    jne     41f
40: shr     $3, %r11
    mov     16(%rsi), %rax
    cmp     %rax, %r11
    je      43f
41: mov     8(%rsi), %r10
    mov     $0, %r11
    jmp     11b
42: mov     $0, %rcx
    mov     $0, %r8
43: mov     %rcx, 0(%rsi)
    mov     %r8, 8(%rsi)
    mov     $0, %rax
    ret
END_FUNCTION libp2p_field_bytes
