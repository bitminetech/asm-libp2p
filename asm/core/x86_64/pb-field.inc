/* Read one field at the current index. Labels 10 through 37 are local
 * to each expansion. The caller supplies the continuation at label 38. */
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
.if CTL_KEEP_LAST
14: mov     %r9, %r10
    and     $127, %r10
    shl     %cl, %r10
    add     %r10, %r8
    mov     8(%rsi), %r10
.else
14: mov     %r9, %rax
    and     $127, %rax
    shl     %cl, %rax
    add     %rax, %r8
.endif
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
