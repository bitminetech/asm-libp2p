/* Aligned copy job and source/state arguments. */
.macro COPY_BODY
    mov     40(%rdi), %r10
    mov     32(%rdi), %r11
    mov     16(%rdi), %rax
    cmp     %r11, %rax
    jb      8f
    sub     %r11, %rax
    cmp     %r10, %rax
    jb      8f
    mov     24(%rdi), %r9
    mov     8(%rdi), %rax
    mov     (%rdi), %rcx
    test    %rcx, %rcx
    jz      3f
    cmp     $(1), %rcx
    jne     9f
    test    %rax, %rax
    jnz     9f
    cmp     %r9, %r11
    jbe     2f
    mov     %r11, %r8
    sub     %r9, %r8
    cmp     %r10, %r8
    jb      9f
2:  mov     %rdx, %rsi
    mov     16(%rdi), %rax
3:  cmp     %r9, %rax
    jb      8f
    sub     %r9, %rax
    cmp     %r10, %rax
    jb      8f
    add     %r9, %rsi
    add     %r11, %rdx
4:  cmp     $(8), %r10
    jb      5f
    mov     (%rsi), %rcx
    mov     %rcx, (%rdx)
    add     $(8), %rsi
    add     $(8), %rdx
    sub     $(8), %r10
    jmp     4b
5:  test    %r10, %r10
    jz      7f
    movb    (%rsi), %cl
    movb    %cl, (%rdx)
    inc     %rsi
    inc     %rdx
    dec     %r10
    jmp     5b
7:  xor     %eax, %eax
    ret
8:  mov     $(1), %eax
    ret
9:  mov     $(LIBP2P_INVALID_CONFIG), %eax
    ret
.endm

/* The raw slices have caller-established extents. The ABI call borrows
 * only the disjoint aligned temporaries in the caller's reserved frame. */
.macro COPY_PACKED work
    mov     %r8, (\work + 96)(%rsp)
    mov     %r9, (\work + 104)(%rsp)
    mov     %r10, (\work + 112)(%rsp)
    mov     %r11, (\work + 120)(%rsp)
    mov     %rsi, (\work + 64)(%rsp)
    mov     %rdi, (\work + 72)(%rsp)
    mov     %rdx, (\work + 80)(%rsp)
    mov     %rdx, (\work + 88)(%rsp)
    movq    $(0), (\work + 0)(%rsp)
    movq    $(0), (\work + 24)(%rsp)
    movq    $(0), (\work + 32)(%rsp)
9070: mov     (\work + 80)(%rsp), %r10
    test    %r10, %r10
    jz      9076f
    mov     $(8), %r11d
    cmp     %r11, %r10
    cmovb   %r10, %r11
    mov     %r11, (\work + 8)(%rsp)
    mov     %r11, (\work + 16)(%rsp)
    mov     %r11, (\work + 40)(%rsp)
    mov     (\work + 64)(%rsp), %rsi
    xor     %ecx, %ecx
9071: movb    (%rsi,%rcx), %al
    movb    %al, (\work + 48)(%rsp,%rcx)
    inc     %rcx
    cmp     %r11, %rcx
    jb      9071b
    lea     (\work + 0)(%rsp), %rdi
    lea     (\work + 48)(%rsp), %rsi
    lea     (\work + 56)(%rsp), %rdx
    call    libp2p_copy
    mov     (\work + 40)(%rsp), %r11
    mov     (\work + 72)(%rsp), %rdi
    xor     %ecx, %ecx
9074: movb    (\work + 56)(%rsp,%rcx), %al
    movb    %al, (%rdi,%rcx)
    inc     %rcx
    cmp     %r11, %rcx
    jb      9074b
    add     %r11, (\work + 64)(%rsp)
    add     %r11, (\work + 72)(%rsp)
    sub     %r11, (\work + 80)(%rsp)
    jmp     9070b
9076: mov     (\work + 64)(%rsp), %rsi
    mov     (\work + 72)(%rsp), %rdi
    mov     (\work + 88)(%rsp), %rdx
    mov     (\work + 96)(%rsp), %r8
    mov     (\work + 104)(%rsp), %r9
    mov     (\work + 112)(%rsp), %r10
    mov     (\work + 120)(%rsp), %r11
    xor     %ecx, %ecx
    mov     %rdi, %rax
.endm

/* Known disjoint buffers. Both bases and their accessible extents are
 * established by the enclosing caller. */
.macro COPY_DIRECT work, dst, src, dst_size, src_size
    mov     %r8, (\work + 96)(%rsp)
    mov     %r9, (\work + 104)(%rsp)
    mov     %r10, (\work + 112)(%rsp)
    mov     %r11, (\work + 120)(%rsp)
    mov     %rsi, (\work + 64)(%rsp)
    mov     %rdi, (\work + 72)(%rsp)
    mov     %rdx, (\work + 88)(%rsp)
    movq    $(0), (\work + 0)(%rsp)
    movq    $(\src_size), (\work + 8)(%rsp)
    movq    $(\dst_size), (\work + 16)(%rsp)
    sub     \src, %rsi
    sub     \dst, %rdi
    mov     %rsi, (\work + 24)(%rsp)
    mov     %rdi, (\work + 32)(%rsp)
    mov     %rdx, (\work + 40)(%rsp)
    lea     (\work + 0)(%rsp), %rdi
    mov     \src, %rsi
    mov     \dst, %rdx
    call    libp2p_copy
    mov     (\work + 88)(%rsp), %rdx
    mov     (\work + 64)(%rsp), %rsi
    mov     (\work + 72)(%rsp), %rdi
    add     %rdx, %rsi
    add     %rdx, %rdi
    mov     (\work + 96)(%rsp), %r8
    mov     (\work + 104)(%rsp), %r9
    mov     (\work + 112)(%rsp), %r10
    mov     (\work + 120)(%rsp), %r11
    xor     %ecx, %ecx
    mov     %rdi, %rax
.endm

/* Both raw positions are in the same aligned state buffer. */
.macro COPY_WITHIN work, size
    mov     %r8, (\work + 96)(%rsp)
    mov     %r9, (\work + 104)(%rsp)
    mov     %r10, (\work + 112)(%rsp)
    mov     %r11, (\work + 120)(%rsp)
    mov     %rsi, (\work + 64)(%rsp)
    mov     %rdi, (\work + 72)(%rsp)
    mov     %rdx, (\work + 88)(%rsp)
    movq    $(1), (\work + 0)(%rsp)
    movq    $(0), (\work + 8)(%rsp)
    movq    $(\size), (\work + 16)(%rsp)
    sub     %rdi, %rsi
    mov     %rsi, (\work + 24)(%rsp)
    movq    $(0), (\work + 32)(%rsp)
    mov     %rdx, (\work + 40)(%rsp)
    mov     %rdi, %rdx
    lea     (\work + 0)(%rsp), %rdi
    lea     (\work + 48)(%rsp), %rsi
    call    libp2p_copy
    mov     (\work + 88)(%rsp), %rdx
    mov     (\work + 64)(%rsp), %rsi
    mov     (\work + 72)(%rsp), %rdi
    add     %rdx, %rsi
    add     %rdx, %rdi
    mov     (\work + 96)(%rsp), %r8
    mov     (\work + 104)(%rsp), %r9
    mov     (\work + 112)(%rsp), %r10
    mov     (\work + 120)(%rsp), %r11
    xor     %ecx, %ecx
    mov     %rdi, %rax
.endm
