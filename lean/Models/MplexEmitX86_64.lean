import Requirements.MplexHeaderX86_64Equal
import Requirements.ChunkTakeX86_64Equal
import X86.Semantics

namespace Libp2p.MplexEmit.X86_64

open X86


set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def sites : List (List UInt8 × Instr) :=
  [([0x53], ⟨.push .q (.reg .rbx), 1⟩),
   ([0x55], ⟨.push .q (.reg .rbp), 1⟩),
   ([0x41,0x54], ⟨.push .q (.reg .r12), 2⟩),
   ([0x41,0x55], ⟨.push .q (.reg .r13), 2⟩),
   ([0x41,0x56], ⟨.push .q (.reg .r14), 2⟩),
   ([0x41,0x57], ⟨.push .q (.reg .r15), 2⟩),
   ([0x48,0x81,0xec,0x98,0x00,0x00,0x00], ⟨.bin .sub .q (.reg .rsp) (.imm 152), 7⟩),
   ([0x49,0x89,0xff], ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩),
   ([0x49,0x89,0xce], ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩),
   ([0x48,0x8b,0x6e,0x08], ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x4c,0x01,0xfd], ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩),
   ([0x48,0x8b,0x5e,0x10], ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi, disp := 16}), 4⟩),
   ([0x48,0x01,0xd3], ⟨.bin .add .q (.reg .rbx) (.reg .rdx), 3⟩),
   ([0x49,0x89,0xdc], ⟨.mov .q (.reg .r12) (.reg .rbx), 3⟩),
   ([0x4c,0x8b,0x6e,0x18], ⟨.mov .q (.reg .r13) (.mem {base := some .rsi, disp := 24}), 4⟩),
   ([0x49,0x01,0xdd], ⟨.bin .add .q (.reg .r13) (.reg .rbx), 3⟩),
   ([0x48,0x8b,0x45,0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 24}), 4⟩),
   ([0x48,0x89,0x04,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x4d,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩),
   ([0x48,0x89,0x4c,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rcx), 5⟩),
   ([0x48,0xa9,0x20,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 32), 6⟩),
   ([0x74,0x2b], ⟨.jcc .e (43), 2⟩),
   ([0x4c,0x89,0xe9], ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩),
   ([0x4c,0x29,0xe1], ⟨.bin .sub .q (.reg .rcx) (.reg .r12), 3⟩),
   ([0x48,0x83,0xf9,0x10], ⟨.bin .cmp .q (.reg .rcx) (.imm 16), 4⟩),
   ([0x0f,0x82,0x11,0x02,0x00,0x00], ⟨.jcc .b (529), 6⟩),
   ([0x48,0x83,0xe0,0x01], ⟨.bin .and .q (.reg .rax) (.imm 1), 4⟩),
   ([0x48,0x83,0xc0,0x05], ⟨.bin .add .q (.reg .rax) (.imm 5), 4⟩),
   ([0x48,0x89,0x44,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩),
   ([0x48,0xc7,0x44,0x24,0x18,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 9⟩),
   ([0xe9,0xfa,0x00,0x00,0x00], ⟨.jmp (.rel (250)), 5⟩),
   ([0x48,0xa9,0x02,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 2), 6⟩),
   ([0x74,0x45], ⟨.jcc .e (69), 2⟩),
   ([0x4c,0x89,0xe9], ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩),
   ([0x4c,0x29,0xe1], ⟨.bin .sub .q (.reg .rcx) (.reg .r12), 3⟩),
   ([0x48,0x83,0xf9,0x30], ⟨.bin .cmp .q (.reg .rcx) (.imm 48), 4⟩),
   ([0x0f,0x82,0xde,0x01,0x00,0x00], ⟨.jcc .b (478), 6⟩),
   ([0x48,0xc7,0x44,0x24,0x10,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 0), 9⟩),
   ([0x48,0x8b,0x44,0x24,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x45,0x31,0xc0], ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩),
   ([0xb9,0x0a,0x00,0x00,0x00], ⟨.mov .d (.reg .rcx) (.imm 10), 5⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩),
   ([0x48,0xf7,0xf1], ⟨.muldiv .div .q (.reg .rcx), 3⟩),
   ([0x83,0xc2,0x30], ⟨.bin .add .d (.reg .rdx) (.imm 48), 3⟩),
   ([0x42,0x88,0x54,0x04,0x20], ⟨.mov .b (.mem {base := some .rsp, index := some .r8, disp := 32}) (.reg .rdx), 5⟩),
   ([0x49,0xff,0xc0], ⟨.un .inc .q (.reg .r8), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75,0xeb], ⟨.jcc .ne (-21), 2⟩),
   ([0x4c,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .r8), 5⟩),
   ([0xe9,0xad,0x00,0x00,0x00], ⟨.jmp (.rel (173)), 5⟩),
   ([0x48,0x8b,0x45,0x58], ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 88}), 4⟩),
   ([0x48,0x83,0xf8,0xff], ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩),
   ([0x74,0x3e], ⟨.jcc .e (62), 2⟩),
   ([0x4c,0x89,0xe9], ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩),
   ([0x4c,0x29,0xe1], ⟨.bin .sub .q (.reg .rcx) (.reg .r12), 3⟩),
   ([0x48,0x83,0xf9,0x11], ⟨.bin .cmp .q (.reg .rcx) (.imm 17), 4⟩),
   ([0x0f,0x82,0x8f,0x01,0x00,0x00], ⟨.jcc .b (399), 6⟩),
   ([0x48,0x83,0xe9,0x10], ⟨.bin .sub .q (.reg .rcx) (.imm 16), 4⟩),
   ([0x4c,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩),
   ([0x48,0x8b,0x50,0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .rax, disp := 8}), 4⟩),
   ([0x48,0x2b,0x50,0x10], ⟨.bin .sub .q (.reg .rdx) (.mem {base := some .rax, disp := 16}), 4⟩),
   ([0x48,0x39,0xca], ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩),
   ([0x48,0x0f,0x43,0xd1], ⟨.cmov .ae .q .rdx (.reg .rcx), 4⟩),
   ([0x48,0x89,0x54,0x24,0x18], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rdx), 5⟩),
   ([0x48,0x8b,0x04,0x24], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x83,0xe0,0x01], ⟨.bin .and .q (.reg .rax) (.imm 1), 4⟩),
   ([0x48,0x83,0xc0,0x01], ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩),
   ([0x48,0x89,0x44,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩),
   ([0xeb,0x65], ⟨.jmp (.rel (101)), 2⟩),
   ([0x48,0x8b,0x04,0x24], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0xa9,0x08,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 8), 6⟩),
   ([0x74,0x30], ⟨.jcc .e (48), 2⟩),
   ([0x48,0xa9,0x10,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 16), 6⟩),
   ([0x75,0x28], ⟨.jcc .ne (40), 2⟩),
   ([0x4c,0x89,0xe9], ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩),
   ([0x4c,0x29,0xe1], ⟨.bin .sub .q (.reg .rcx) (.reg .r12), 3⟩),
   ([0x48,0x83,0xf9,0x10], ⟨.bin .cmp .q (.reg .rcx) (.imm 16), 4⟩),
   ([0x0f,0x82,0x3d,0x01,0x00,0x00], ⟨.jcc .b (317), 6⟩),
   ([0x48,0x83,0xe0,0x01], ⟨.bin .and .q (.reg .rax) (.imm 1), 4⟩),
   ([0x48,0x83,0xc0,0x03], ⟨.bin .add .q (.reg .rax) (.imm 3), 4⟩),
   ([0x48,0x89,0x44,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩),
   ([0x48,0xc7,0x44,0x24,0x18,0x00,0x00,0x00,0x00], ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 0), 9⟩),
   ([0xeb,0x29], ⟨.jmp (.rel (41)), 2⟩),
   ([0x48,0x8b,0x04,0x24], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0xa9,0x40,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 64), 6⟩),
   ([0x0f,0x84,0x15,0x01,0x00,0x00], ⟨.jcc .e (277), 6⟩),
   ([0x48,0xa9,0x10,0x00,0x00,0x00], ⟨.bin .test .q (.reg .rax) (.imm 16), 6⟩),
   ([0x0f,0x84,0x09,0x01,0x00,0x00], ⟨.jcc .e (265), 6⟩),
   ([0x48,0x81,0x0c,0x24,0x00,0x01,0x00,0x00], ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 256), 8⟩),
   ([0xe9,0xfc,0x00,0x00,0x00], ⟨.jmp (.rel (252)), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x08], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0xc1,0xe6,0x03], ⟨.shift .shl .q (.reg .rsi) (.imm8 3), 4⟩),
   ([0x48,0x0b,0x74,0x24,0x10], ⟨.bin .or .q (.reg .rsi) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x18], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x89,0x74,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rdx), 5⟩),
   ([0x48,0x8d,0x7c,0x24,0x40], ⟨.lea .q .rdi {base := some .rsp, disp := 64}, 5⟩),
   ([0x48,0x8d,0x74,0x24,0x50], ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩),
   ([0xe8,0xb7,0xf9,0xff,0xff], ⟨.call (.rel (-1609)), 5⟩),
   ([0x48,0x8b,0x4c,0x24,0x50], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 80}), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x58], ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩),
   ([0x0f,0xb6,0x16], ⟨.movx .zero .d .b .rdx (.mem {base := some .rsi}), 3⟩),
   ([0x41,0x88,0x14,0x24], ⟨.mov .b (.mem {base := some .r12}) (.reg .rdx), 4⟩),
   ([0x48,0xff,0xc6], ⟨.un .inc .q (.reg .rsi), 3⟩),
   ([0x49,0xff,0xc4], ⟨.un .inc .q (.reg .r12), 3⟩),
   ([0x48,0xff,0xc9], ⟨.un .dec .q (.reg .rcx), 3⟩),
   ([0x75,0xee], ⟨.jcc .ne (-18), 2⟩),
   ([0x48,0x8b,0x4c,0x24,0x68], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 104}), 5⟩),
   ([0x48,0x8d,0x74,0x24,0x70], ⟨.lea .q .rsi {base := some .rsp, disp := 112}, 5⟩),
   ([0x0f,0xb6,0x16], ⟨.movx .zero .d .b .rdx (.mem {base := some .rsi}), 3⟩),
   ([0x41,0x88,0x14,0x24], ⟨.mov .b (.mem {base := some .r12}) (.reg .rdx), 4⟩),
   ([0x48,0xff,0xc6], ⟨.un .inc .q (.reg .rsi), 3⟩),
   ([0x49,0xff,0xc4], ⟨.un .inc .q (.reg .r12), 3⟩),
   ([0x48,0xff,0xc9], ⟨.un .dec .q (.reg .rcx), 3⟩),
   ([0x75,0xee], ⟨.jcc .ne (-18), 2⟩),
   ([0x48,0x8b,0x44,0x24,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x16], ⟨.jcc .e (22), 2⟩),
   ([0x48,0x83,0xf8,0x03], ⟨.bin .cmp .q (.reg .rax) (.imm 3), 4⟩),
   ([0x72,0x33], ⟨.jcc .b (51), 2⟩),
   ([0x48,0x83,0xf8,0x05], ⟨.bin .cmp .q (.reg .rax) (.imm 5), 4⟩),
   ([0x72,0x78], ⟨.jcc .b (120), 2⟩),
   ([0x48,0x81,0x0c,0x24,0x00,0x01,0x00,0x00], ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 256), 8⟩),
   ([0xeb,0x78], ⟨.jmp (.rel (120)), 2⟩),
   ([0x48,0x8b,0x4c,0x24,0x18], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0xff,0xc9], ⟨.un .dec .q (.reg .rcx), 3⟩),
   ([0x0f,0xb6,0x54,0x0c,0x20], ⟨.movx .zero .d .b .rdx (.mem {base := some .rsp, index := some .rcx, disp := 32}), 5⟩),
   ([0x41,0x88,0x14,0x24], ⟨.mov .b (.mem {base := some .r12}) (.reg .rdx), 4⟩),
   ([0x49,0xff,0xc4], ⟨.un .inc .q (.reg .r12), 3⟩),
   ([0x48,0x85,0xc9], ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩),
   ([0x75,0xec], ⟨.jcc .ne (-20), 2⟩),
   ([0x48,0x83,0x24,0x24,0xfd], ⟨.bin .and .q (.mem {base := some .rsp}) (.imm (-3)), 5⟩),
   ([0xe9,0xac,0xfe,0xff,0xff], ⟨.jmp (.rel (-340)), 5⟩),
   ([0x48,0x89,0xef], ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩),
   ([0x4c,0x89,0xe6], ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩),
   ([0x48,0x8b,0x54,0x24,0x18], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 24}), 5⟩),
   ([0x48,0x8b,0x47,0x58], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 88}), 4⟩),
   ([0x4c,0x29,0xff], ⟨.bin .sub .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x89,0x44,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩),
   ([0x48,0x89,0x54,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rdx), 5⟩),
   ([0x48,0x89,0x7c,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0xf2], ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩),
   ([0x48,0x83,0xe6,0x07], ⟨.bin .and .q (.reg .rsi) (.imm 7), 4⟩),
   ([0x48,0x89,0x74,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rsi), 5⟩),
   ([0x48,0x83,0xe2,0xf8], ⟨.bin .and .q (.reg .rdx) (.imm (-8)), 4⟩),
   ([0x4c,0x89,0xff], ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x40], ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩),
   ([0xe8,0x2e,0xf9,0xff,0xff], ⟨.call (.rel (-1746)), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x48], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩),
   ([0x49,0x01,0xc4], ⟨.bin .add .q (.reg .r12) (.reg .rax), 3⟩),
   ([0xe9,0x61,0xfe,0xff,0xff], ⟨.jmp (.rel (-415)), 5⟩),
   ([0x48,0x83,0x0c,0x24,0x10], ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 16), 5⟩),
   ([0xe9,0xdb,0xfe,0xff,0xff], ⟨.jmp (.rel (-293)), 5⟩),
   ([0x48,0x8b,0x04,0x24], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x89,0x45,0x18], ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rax), 4⟩),
   ([0x49,0x29,0xdc], ⟨.bin .sub .q (.reg .r12) (.reg .rbx), 3⟩),
   ([0x4d,0x89,0x26], ⟨.mov .q (.mem {base := some .r14}) (.reg .r12), 3⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x81,0xc4,0x98,0x00,0x00,0x00], ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩),
   ([0x41,0x5f], ⟨.pop .q (.reg .r15), 2⟩),
   ([0x41,0x5e], ⟨.pop .q (.reg .r14), 2⟩),
   ([0x41,0x5d], ⟨.pop .q (.reg .r13), 2⟩),
   ([0x41,0x5c], ⟨.pop .q (.reg .r12), 2⟩),
   ([0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   ([0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 17, 20, 23, 27, 30, 34, 37, 40, 44, 47, 51, 55, 59, 64, 70, 72, 75, 78, 82, 88, 92, 96, 101, 110, 115, 121, 123, 126, 129, 133, 139, 148, 153, 156, 161, 163, 166, 169, 174, 177, 180, 182, 187, 192, 196, 200, 202, 205, 208, 212, 218, 222, 225, 229, 233, 236, 240, 245, 249, 253, 257, 262, 264, 268, 274, 276, 282, 284, 287, 290, 294, 300, 304, 308, 313, 322, 324, 328, 334, 340, 346, 352, 360, 365, 370, 374, 379, 384, 389, 394, 399, 404, 409, 414, 419, 422, 426, 429, 432, 435, 437, 442, 447, 450, 454, 457, 460, 463, 465, 470, 473, 475, 479, 481, 485, 487, 495, 497, 502, 505, 510, 514, 517, 520, 522, 527, 532, 535, 538, 543, 547, 550, 555, 560, 565, 568, 572, 577, 581, 584, 589, 594, 599, 602, 607, 612, 617, 621, 625, 628, 631, 633, 640, 642, 644, 646, 648, 649, 650]
def instructions : List Instr := (sites).map Prod.snd

/-- Match only complete encodings in this program's scoped decode table. -/
def decode (bytes : List UInt8) : Option Instr :=
  ((sites).find? fun site => bytes.take site.1.length == site.1).map Prod.snd

theorem image_decode :
    (offsets).map (fun offset => decode ((image).drop offset)) = (instructions).map some := by
  decide +kernel

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range (image).length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

theorem encoded_extents :
    ((offsets).zip (instructions)).map (fun site => site.1 + site.2.len) =
      (offsets).drop 1 ++ [(image).length] := by decide +kernel

theorem fetch_site (base : Val) (s : Cpu) (i : Nat) (endImage : i < (offsets).length)
    (loaded : ImageLoaded base s.mem) (pc : s.rip = base + BitVec.ofNat 64 (offsets)[i]) :
    fetch base s = some (instructions)[i]! := by
  have inside : ∀ offset ∈ offsets, offset < 2^64 := by decide +kernel
  have member : (offsets)[i] ∈ offsets := List.getElem_mem endImage
  have byteOffset : (s.rip - base).toNat = (offsets)[i] := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (inside _ member)]
  have decoded := congrArg (fun is : List (Option Instr) => is[i]?) (image_decode)
  have fit : i < (instructions).length := endImage
  simp only [List.getElem?_map, List.getElem?_eq_getElem endImage, List.getElem?_eq_getElem fit,
    Option.map_some] at decoded
  unfold fetch
  rw [byteOffset, if_pos member, loaded]
  simpa [getElem!_pos, fit] using Option.some.inj decoded


/-- Physical VarintPut displacement in the linked core. -/
abbrev placement : MplexHeader.X86_64.Placement :=
  ⟨-41056, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Libp2p.MplexEmit.X86_64
