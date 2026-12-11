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

/*
 * libp2p_pb_next(p, end) -> rax: 1 for a field, 0 at the end, NONE when the
 * bytes are not well formed; rdx the field number, rcx the wire type, rsi
 * the value (varint, 32- or 64-bit) or the start of the bytes (type 2), rdi
 * the length of the bytes, r8 the position after the field.
 */
LOCAL_FUNCTION libp2p_pb_next
    ENTER   48
    mov     %rdi, %rbx
    mov     %rsi, %rbp
    cmp     %rbp, %rbx
    jae     80f
    VARINT_GET
    test    %rdx, %rdx
    jz      90f
    cmp     $NONE, %rdx
    je      90f
    add     %rdx, %rbx
    mov     %rax, %r12
    shr     $3, %r12
    mov     %rax, %r13
    and     $7, %r13
    test    %r12, %r12
    jz      90f
    test    %r13, %r13
    jnz     1f
    mov     %rbx, %rdi                      /* varint */
    mov     %rbp, %rsi
    VARINT_GET
    test    %rdx, %rdx
    jz      90f
    cmp     $NONE, %rdx
    je      90f
    mov     %rax, %rsi
    xor     %edi, %edi
    lea     (%rbx,%rdx), %r8
    jmp     70f
1:  cmp     $1, %r13
    jne     2f
    mov     %rbp, %rax                      /* 64-bit */
    sub     %rbx, %rax
    cmp     $8, %rax
    jb      90f
    mov     (%rbx), %rsi
    xor     %edi, %edi
    lea     8(%rbx), %r8
    jmp     70f
2:  cmp     $5, %r13
    jne     3f
    mov     %rbp, %rax                      /* 32-bit */
    sub     %rbx, %rax
    cmp     $4, %rax
    jb      90f
    movl    (%rbx), %esi
    xor     %edi, %edi
    lea     4(%rbx), %r8
    jmp     70f
3:  cmp     $2, %r13
    jne     90f
    mov     %rbx, %rdi                      /* length-delimited */
    mov     %rbp, %rsi
    VARINT_GET
    test    %rdx, %rdx
    jz      90f
    cmp     $NONE, %rdx
    je      90f
    lea     (%rbx,%rdx), %rsi
    mov     %rbp, %rcx
    sub     %rsi, %rcx
    cmp     %rcx, %rax
    ja      90f
    mov     %rax, %rdi
    lea     (%rsi,%rax), %r8
70: mov     $1, %eax
    mov     %r12, %rdx
    mov     %r13, %rcx
    jmp     99f
80: xor     %eax, %eax
    mov     %rbx, %r8
    jmp     99f
90: mov     $NONE, %rax
99: LEAVE   48
END_FUNCTION libp2p_pb_next
