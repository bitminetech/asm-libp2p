/*
 * The caller supplies an aligned destination span in rdi and a proven
 * writable extent in rsi. The job's three words share no state bytes.
 */
.macro ZERO_FULL slot
    mov     %rsi, \slot(%rsp)
    movq    $0, (\slot + 8)(%rsp)
    mov     %rsi, (\slot + 16)(%rsp)
    mov     %rdi, %rsi
    lea     \slot(%rsp), %rdi
    call    libp2p_zero
.endm

.macro ZERO_RANGE slot, base, extent
    sub     \base, %rdi
    mov     %rdi, (\slot + 8)(%rsp)
    mov     %rsi, (\slot + 16)(%rsp)
    mov     \extent, %rdi
    mov     %rdi, \slot(%rsp)
    mov     \base, %rsi
    lea     \slot(%rsp), %rdi
    call    libp2p_zero
.endm
