/* ControlExtensions. The transfer holds offset, count, flags,
 * penalty increment (one) and the binary64 behaviour counter.
 * Track the last scalar with key 80 through the scan. */
LOCAL_FUNCTION libp2p_ctl_extensions
    UNWIND_END_PROLOGUE

    mov     16(%rsi), %rax
    and     $(PF_EXT_SEEN | PF_EXT_GOT), %rax
    cmp     $0, %rax
    jne     45f
    mov     $0, %rax
.set CTL_KEEP_LAST, 1
.include "pb-field.inc"
.set CTL_KEEP_LAST, 0
38: cmp     $1, %r10
    jne     41f
    cmp     $80, %r11
    jne     40f
    mov     %rcx, %rax
40: mov     8(%rsi), %r10
    mov     $0, %r11
    jmp     11b
41: mov     16(%rsi), %r9
    cmp     $0, %rax
    je      42f
    or      $PF_PARTIAL, %r9
42: or      $PF_EXT_GOT, %r9
    mov     %r9, 16(%rsi)
    mov     $0, %rax
    ret
45: mov     %rsi, %rdi
    add     $32, %rdi
    add     $24, %rsi
    ADD_TO_COUNTER
END_FUNCTION libp2p_ctl_extensions
