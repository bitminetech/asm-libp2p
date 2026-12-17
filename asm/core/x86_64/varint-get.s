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
10: mov     0(%rsi), %r9
    add     %r9, %rdi
    mov     8(%rsi), %r10
    mov     $0, %rdx
    mov     $0, %r11
    cmp     $0, %r10
    je      36f
11: mov     $0, %rcx
    mov     $0, %r8
12: cmp     %r10, %rdx
    jae     35f
13: movzbl  (%rdi,%rdx), %r9d
    add     $1, %rdx
    cmp     $63, %rcx
    je      16f
14: mov     %r9, %rax
    and     $127, %rax
    shl     %cl, %rax
    add     %rax, %r8
    cmp     $128, %r9
    jb      17f
15: add     $7, %rcx
    jmp     12b
16: cmp     $0, %r9
    jne     35f
17: cmp     $0, %r11
    jne     30f
18: cmp     $8, %r8
    jb      35f
19: mov     %r8, %r11
    mov     %r8, %r9
    and     $7, %r9
    cmp     $0, %r9
    je      11b
20: cmp     $2, %r9
    je      11b
21: cmp     $1, %r9
    je      25f
22: cmp     $5, %r9
    jne     35f
23: sub     %rdx, %r10
    cmp     $4, %r10
    jb      35f
24: mov     $32, %r10
    jmp     27f
25: sub     %rdx, %r10
    cmp     $8, %r10
    jb      35f
26: mov     $64, %r10
27: mov     $0, %r8
    mov     $0, %rcx
28: movzbl  (%rdi,%rdx), %r9d
    shl     %cl, %r9
    add     %r9, %r8
    add     $1, %rdx
    add     $8, %rcx
    cmp     %r10, %rcx
    jne     28b
29: jmp     33f
30: mov     %r11, %r9
    and     $7, %r9
    cmp     $0, %r9
    je      33f
31: sub     %rdx, %r10
    cmp     %r8, %r10
    jb      35f
32: mov     %rdx, %rcx
    add     %r8, %rdx
    jmp     34f
33: mov     %r8, %rcx
    mov     $0, %r8
34: mov     $1, %r10
    jmp     38f
35: mov     $-1, %r10
    jmp     37f
36: mov     $0, %r10
37: mov     $0, %r11
    mov     $0, %rcx
    mov     $0, %r8
    mov     $0, %rdx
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
