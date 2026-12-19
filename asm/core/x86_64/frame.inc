/*
 * Frame and helper macros of the x86-64 core (System V AMD64 psABI), AT&T
 * syntax. The functions and their steps follow the ARM64 core one for one.
 *
 * Inside libp2p_step, r15 holds the state and r14 the scratch; no function
 * changes them. The ARM64 x19 to x22 are rbx, rbp, r12 and r13 here; x23 to
 * x26 sit in the frame at X23(%rsp) to X26(%rsp).
 *
 * Constants in macros are written $(n): in a macro without named
 * parameters, the Mach-O assembler reads $0 to $9 as positional arguments.
 */

.set X23, 0
.set X24, 8
.set X25, 16
.set X26, 24

/*
 * Frame of a non-leaf function: rbx, rbp, r12-r15 pushed, then from rsp:
 * the x23-x26 slots (32 bytes), extra bytes at 32(%rsp) (ARM64 [sp, k] for
 * k below extra), then locals at 32 + extra (ARM64 [sp, extra + 96 + k]),
 * then 8 bytes so that rsp is 16-byte aligned at each call.
 */
.macro ENTER locals, extra=0
    push    %rbx
    UNWIND_PUSH %rbx
    push    %rbp
    UNWIND_PUSH %rbp
    push    %r12
    UNWIND_PUSH %r12
    push    %r13
    UNWIND_PUSH %r13
    push    %r14
    UNWIND_PUSH %r14
    push    %r15
    UNWIND_PUSH %r15
    sub     $(40 + \extra + \locals), %rsp
    UNWIND_ALLOC (40 + \extra + \locals)
    UNWIND_END_PROLOGUE
.endm

.macro LEAVE locals, extra=0
    UNWIND_BEGIN_EPILOGUE
    add     $(40 + \extra + \locals), %rsp
    UNWIND_FREE (40 + \extra + \locals)
    pop     %r15
    UNWIND_POP %r15
    pop     %r14
    UNWIND_POP %r14
    pop     %r13
    UNWIND_POP %r13
    pop     %r12
    UNWIND_POP %r12
    pop     %rbp
    UNWIND_POP %rbp
    pop     %rbx
    UNWIND_POP %rbx
    UNWIND_END_EPILOGUE
    ret
.endm

/* Frame of a function that keeps no register: 8 bytes, so rsp is 16-byte aligned at each call. */
.macro FRAME
    sub     $(8), %rsp
    UNWIND_ALLOC 8
    UNWIND_END_PROLOGUE
.endm

.macro UNFRAME
    UNWIND_BEGIN_EPILOGUE
    add     $(8), %rsp
    UNWIND_FREE 8
    UNWIND_END_EPILOGUE
    ret
.endm

/* reg = state + the u64 at state + field: a table base. */
.macro TABLE reg, field
    mov     \field(%r15), \reg
    add     %r15, \reg
.endm

/* reg = the config field of the state. */
.macro CFG reg, field
    mov     (ST_CONFIG + \field)(%r15), \reg
.endm

/* reg = scratch + off. */
.macro SCR reg, off
    lea     \off(%r14), \reg
.endm

/* A ByteList header at off(base): size, offset 24, count (a register). */
.macro BYTELIST base, off, size, count
    mov     \count, (\off + 16)(\base)
    movq    $\size, \off(\base)
    movq    $LIBP2P_BL_FIXED, (\off + 8)(\base)
.endm

/* Build aligned arguments in this caller's reserved frame, then copy only
 * the produced bytes to its wire cursor. The callee has fixed-size output. */
.macro VARINT_PUT off
    mov     %rsi, \off(%rsp)
    mov     %rdi, (\off + 32)(%rsp)
    mov     %rdx, (\off + 40)(%rsp)
    lea     \off(%rsp), %rdi
    lea     (\off + 8)(%rsp), %rsi
    call    libp2p_varint_put
    mov     (\off + 8)(%rsp), %rcx
    lea     (\off + 16)(%rsp), %rsi
    mov     (\off + 32)(%rsp), %rdi
    rep movsb
    mov     %rdi, %rax
    mov     (\off + 32)(%rsp), %rdi
    mov     (\off + 40)(%rsp), %rdx
.endm

/* Stage the size and kind in a private request. Step sets the action list
 * offset to BL_FIXED. Recover the new record from the committed byte count. */
.macro APPEND_ACTION slot
    mov     %rsi, \slot(%rsp)
    mov     %rdi, (\slot + 8)(%rsp)
    mov     SC_ACTIONS(%r14), %rdi
    lea     \slot(%rsp), %rsi
    call    libp2p_action
    test    %rax, %rax
    jne     991f
    mov     SC_ACTIONS(%r14), %rax
    mov     LIBP2P_BL_COUNT(%rax), %rcx
    sub     \slot(%rsp), %rcx
    lea     LIBP2P_BL_FIXED(%rax,%rcx), %rax
    jmp     992f
991: xor    %eax, %eax
992:
.endm

/* Use the step's explicit ActionList and reserve field, with a private result. */
.macro ACTION_ROOM result
    mov     SC_ACTIONS(%r14), %rdi
    lea     SC_RESERVE(%r14), %rsi
    lea     \result(%rsp), %rdx
    call    libp2p_room
    mov     \result(%rsp), %rax
.endm

/* Snapshot the portable phase word, then read the Boolean result. */
.macro CONN_LIVE conn, slot
    movl    C_PHASE(\conn), %eax
    mov     %rax, \slot(%rsp)
    lea     \slot(%rsp), %rdi
    lea     (\slot + 8)(%rsp), %rsi
    call    libp2p_conn_live
    mov     (\slot + 8)(%rsp), %rax
.endm

/* Check the borrowed peer record and reload the Boolean from a caller-owned word. */
.macro GS_READY slot
    lea     \slot(%rsp), %rsi
    call    libp2p_gs_ready
    mov     \slot(%rsp), %rax
.endm

/* Stage only a borrowed right slice of matching length. Other spans use their
 * actual aligned base and the caller-established accessible extent. */
.macro COMPARE_BYTES work, left_extent, right_extent, stage_right, left_offset
    .if \stage_right
    cmp     %rsi, %rcx
    jne     9062f
    cmp     $\right_extent, %rcx
    ja      9062f
    lea     (\work + 64)(%rsp), %r8
    xor     %r9d, %r9d
9060:
    cmp     %rcx, %r9
    jae     9061f
    movzbl  (%rdx,%r9), %r10d
    mov     %r10b, (%r8,%r9)
    inc     %r9
    jmp     9060b
9061:
    mov     %r8, %rdx
    mov     %rcx, (\work + 16)(%rsp)
    .else
    movq    $\right_extent, (\work + 16)(%rsp)
    .endif
    movq    $\left_extent, \work(%rsp)
    .if !\left_offset
    movq    $(0), (\work + 8)(%rsp)
    .endif
    movq    $(0), (\work + 24)(%rsp)
    mov     %rsi, (\work + 32)(%rsp)
    mov     %rcx, (\work + 40)(%rsp)
    movq    $(0), (\work + 48)(%rsp)
    mov     %rdi, %rsi
    lea     \work(%rsp), %rdi
    lea     (\work + 48)(%rsp), %rcx
    call    libp2p_compare
    mov     (\work + 48)(%rsp), %rax
    .if \stage_right
    mov     (\work + 40)(%rsp), %r8
    lea     (\work + 64)(%rsp), %r9
9064:
    test    %r8, %r8
    jz      9063f
    movb    $(0), (%r9)
    inc     %r9
    dec     %r8
    jmp     9064b
9062:
    xor     %eax, %eax
9063:
    .endif
.endm

/* Convert the selected connection and failure reason to a private
 * two-word request in the caller's local storage. The preceding lookup or
 * framing operation has finished using these words before this call. */
.macro CALL_CONN_CLOSE slot
    sub     %r15, %rdi
    mov     %rsi, \slot(%rsp)
    mov     %rdi, (\slot + 8)(%rsp)
    mov     %r15, %rdi
    lea     \slot(%rsp), %rsi
    mov     SC_ACTIONS(%r14), %rdx
    lea     SC_NOW(%r14), %rcx
    call    libp2p_conn_close
.endm
