/* IDONTWANT(input, transfer, ring). The transfer carries the input span,
 * slot and message limits, remaining IDs, heartbeat, head and message count.
 * Each bytes field numbered one consumes an ID, including invalid lengths. */
LOCAL_FUNCTION libp2p_ctl_idontwant
    UNWIND_END_PROLOGUE
    mov     %rdx, %rax
    mov     16(%rsi), %r9
    cmp     $0, %r9
    je      49f
    mov     56(%rsi), %r9
    mov     24(%rsi), %r10
    cmp     %r10, %r9
    jae     49f
    add     $1, %r9
    mov     %r9, 56(%rsi)
    mov     32(%rsi), %r9
    cmp     $0, %r9
    je      49f
.set CTL_KEEP_LAST, 1
.include "pb-field.inc"
.set CTL_KEEP_LAST, 0
38: cmp     $1, %r10
    jne     49f
    cmp     $10, %r11
    jne     47f
    mov     32(%rsi), %r9
    sub     $1, %r9
    mov     %r9, 32(%rsi)
    mov     %r8, %r9
    sub     $1, %r9
    cmp     $32, %r9
    jae     46f
    mov     48(%rsi), %r9
    imul    $48, %r9, %r10
    add     %rax, %r10
    add     $1, %r9
    mov     16(%rsi), %r11
    cmp     %r11, %r9
    jne     43f
    mov     $0, %r9
43: mov     %r9, 48(%rsi)
    mov     40(%rsi), %r9
    mov     %r9, (%r10)
    mov     %r8, 8(%r10)
    add     $16, %r10
44: movzbl  (%rdi,%rcx), %r9d
    movb    %r9b, (%r10)
    add     $1, %rcx
    add     $1, %r10
    sub     $1, %r8
    cmp     $0, %r8
    jne     44b
46: mov     32(%rsi), %r9
    cmp     $0, %r9
    je      49f
47: mov     8(%rsi), %r10
    mov     $0, %r11
    jmp     11b
49: mov     $0, %rax
    ret
END_FUNCTION libp2p_ctl_idontwant
