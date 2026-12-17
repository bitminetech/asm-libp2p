/* Read one field at the current index. Labels 10 through 37 are local
 * to each expansion. The caller supplies the continuation at label 38. */
10: ld      a6, 0(a1)
    add     a0, a0, a6
    ld      t3, 8(a1)
    li      a3, 0
    li      t4, 0
    beq     t3, zero, 36f
11: li      a4, 0
    li      a5, 0
12: bgeu    a3, t3, 35f
13: add     t0, a0, a3
    lbu     a6, 0(t0)
    addi    a3, a3, 1
    li      t0, 63
    beq     a4, t0, 16f
14: mv      a7, a6
    andi    a7, a7, 127
    sll     a7, a7, a4
    add     a5, a5, a7
    li      t0, 128
    bltu    a6, t0, 17f
15: addi    a4, a4, 7
    j       12b
16: bne     a6, zero, 35f
17: bne     t4, zero, 30f
18: li      t0, 8
    bltu    a5, t0, 35f
19: mv      t4, a5
    mv      a6, a5
    andi    a6, a6, 7
    beq     a6, zero, 11b
20: li      t0, 2
    beq     a6, t0, 11b
21: li      t0, 1
    beq     a6, t0, 25f
22: li      t0, 5
    bne     a6, t0, 35f
23: sub     t3, t3, a3
    li      t0, 4
    bltu    t3, t0, 35f
24: li      t3, 32
    j       27f
25: sub     t3, t3, a3
    li      t0, 8
    bltu    t3, t0, 35f
26: li      t3, 64
27: li      a5, 0
    li      a4, 0
28: add     t0, a0, a3
    lbu     a6, 0(t0)
    sll     a6, a6, a4
    add     a5, a5, a6
    addi    a3, a3, 1
    addi    a4, a4, 8
    bne     a4, t3, 28b
29: j       33f
30: mv      a6, t4
    andi    a6, a6, 7
    beq     a6, zero, 33f
31: sub     t3, t3, a3
    bltu    t3, a5, 35f
32: mv      a4, a3
    add     a3, a3, a5
    j       34f
33: mv      a4, a5
    li      a5, 0
34: li      t3, 1
    j       38f
35: li      t3, -1
    j       37f
36: li      t3, 0
37: li      t4, 0
    li      a4, 0
    li      a5, 0
    li      a3, 0
