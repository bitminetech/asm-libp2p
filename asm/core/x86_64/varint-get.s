/* Input: aligned prefix and extents { staged, original }. Output: value and count.
 * Zero count reports an incomplete prefix, and all-ones reports malformed.
 * A nonterminal tenth byte can be classified from the extent alone.
 */
LOCAL_FUNCTION libp2p_varint_get
    UNWIND_END_PROLOGUE
    mov     8(%rsi), %r11
    mov     (%rsi), %rsi
    xor     %r8d, %r8d                       /* value */
    xor     %r9d, %r9d                       /* count */
    xor     %ecx, %ecx                       /* shift */
1:  cmp     %rsi, %r9
    jae     8f
    movzbl  (%rdi,%r9), %r10d
    inc     %r9
    cmp     $10, %r9
    je      6f
    mov     %r10d, %eax
    and     $127, %eax
    shl     %cl, %rax
    add     %rax, %r8
    add     $7, %ecx
    test    $128, %r10d
    jnz     1b
    jmp     9f
6:  test    %r10d, %r10d                   /* only zero can terminate byte 10 */
    jz      9f
    and     $254, %r10d
    cmp     $128, %r10d                   /* only payload 0 or 1 can truncate */
    jne     7f
    cmp     $10, %r11                     /* byte 11 need not be read */
    je      8f
7:  xor     %r8d, %r8d
    mov     $-1, %r9
    jmp     9f
8:  xor     %r8d, %r8d
    xor     %r9d, %r9d
9:  mov     %r8, (%rdx)
    mov     %r9, 8(%rdx)
    xor     %eax, %eax
    ret
END_FUNCTION libp2p_varint_get

/* One field, with relative offsets into the input. A zero saved key
 * selects the first varint. Fixed values are read one byte at a time. */
LOCAL_FUNCTION libp2p_pb_next
    UNWIND_END_PROLOGUE
.set CTL_KEEP_LAST, 0
.include "pb-field.inc"
38: mov     %r11, %r9
    and     $7, %r9
    shr     $3, %r11
    mov     %r10, 0(%rsi)
    mov     %r11, 8(%rsi)
    mov     %r9, 16(%rsi)
    mov     %rcx, 24(%rsi)
    mov     %r8, 32(%rsi)
    mov     %rdx, 40(%rsi)
    mov     $0, %rax
    ret
END_FUNCTION libp2p_pb_next

/* Keep the protocol literals at their reviewed offsets. */
.space 103
