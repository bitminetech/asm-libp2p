import X86.Semantics
import Reference.PeerScore
import Models.HeapFreeX86_64Contract

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
namespace Libp2p.PeerScore.X86_64

open X86

def sites : List (List UInt8 × Instr) :=
  [([0x53], ⟨.push .q (.reg .rbx), 1⟩),
   ([0x55], ⟨.push .q (.reg .rbp), 1⟩),
   ([0x41,0x54], ⟨.push .q (.reg .r12), 2⟩),
   ([0x41,0x55], ⟨.push .q (.reg .r13), 2⟩),
   ([0x41,0x56], ⟨.push .q (.reg .r14), 2⟩),
   ([0x41,0x57], ⟨.push .q (.reg .r15), 2⟩),
   ([0x48,0x83,0xec,0x68], ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩),
   ([0x49,0x89,0xff], ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩),
   ([0x48,0x89,0xf3], ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩),
   ([0x49,0x89,0xce], ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩),
   ([0x48,0x8b,0x02], ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩),
   ([0x48,0x89,0x04,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩),
   ([0x48,0x89,0xf7], ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩),
   ([0x66,0x0f,0x57,0xc0], ⟨.vbin .xorpd .x0 .x0, 4⟩),
   ([0xf2,0x0f,0x11,0x44,0x24,0x20], ⟨.vmovsst .q {base := some .rsp, disp := 32} .x0, 6⟩),
   ([0x49,0x83,0xbf,0x98,0x03,0x00,0x00,0x00], ⟨.bin .cmp .q (.mem {base := some .r15, disp := 920}) (.imm 0), 8⟩),
   ([0x0f,0x84,0xa4,0x02,0x00,0x00], ⟨.jcc .e (676), 6⟩),
   ([0x4c,0x29,0xff], ⟨.bin .sub .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x89,0x7c,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩),
   ([0x4c,0x89,0xff], ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x30], ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x38], ⟨.lea .q .rdx {base := some .rsp, disp := 56}, 5⟩),
   ([0xe8,0xdd,0x8c,0xff,0xff], ⟨.call (.rel (-29475)), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x38], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩),
   ([0x48,0x89,0xc5], ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩),
   ([0x45,0x31,0xe4], ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩),
   ([0x4d,0x8b,0xaf,0x48,0x05,0x00,0x00], ⟨.mov .q (.reg .r13) (.mem {base := some .r15, disp := 1352}), 7⟩),
   ([0x4d,0x39,0xec], ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩),
   ([0x0f,0x83,0xa2,0x01,0x00,0x00], ⟨.jcc .ae (418), 6⟩),
   ([0x4c,0x89,0xe7], ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩),
   ([0x48,0x89,0x7c,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x50], ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rdx), 5⟩),
   ([0x4c,0x89,0xff], ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x40], ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x48], ⟨.lea .q .rdx {base := some .rsp, disp := 72}, 5⟩),
   ([0xe8,0x2e,0xff,0xff,0xff], ⟨.call (.rel (-210)), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x48], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x40], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x50], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 80}), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x58], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 88}), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f,0x84,0x59,0x01,0x00,0x00], ⟨.jcc .e (345), 6⟩),
   ([0x4c,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩),
   ([0x48,0x89,0x44,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩),
   ([0x48,0x89,0xef], ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩),
   ([0x4c,0x89,0xe6], ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩),
   ([0x48,0x89,0x7c,0x24,0x40], ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x48], ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rsi), 5⟩),
   ([0x48,0x89,0x54,0x24,0x58], ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rdx), 5⟩),
   ([0x4c,0x89,0xff], ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x40], ⟨.lea .q .rsi {base := some .rsp, disp := 64}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x50], ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩),
   ([0xe8,0xd2,0x8c,0xff,0xff], ⟨.call (.rel (-29486)), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x50], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 80}), 5⟩),
   ([0x48,0x8b,0x7c,0x24,0x40], ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 64}), 5⟩),
   ([0x48,0x8b,0x74,0x24,0x48], ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 72}), 5⟩),
   ([0x48,0x8b,0x54,0x24,0x58], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 88}), 5⟩),
   ([0x4c,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩),
   ([0x48,0x89,0x44,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩),
   ([0x4c,0x8b,0x5c,0x24,0x08], ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x4c,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x66,0x0f,0x57,0xd2], ⟨.vbin .xorpd .x2 .x2, 4⟩),
   ([0x49,0xf7,0x02,0x02,0x00,0x00,0x00], ⟨.bin .test .q (.mem {base := some .r10}) (.imm 2), 7⟩),
   ([0x0f,0x84,0x9a,0x00,0x00,0x00], ⟨.jcc .e (154), 6⟩),
   ([0x4c,0x8b,0x04,0x24], ⟨.mov .q (.reg .r8) (.mem {base := some .rsp}), 4⟩),
   ([0x4d,0x2b,0x42,0x08], ⟨.bin .sub .q (.reg .r8) (.mem {base := some .r10, disp := 8}), 4⟩),
   ([0x4d,0x8b,0x4b,0x10], ⟨.mov .q (.reg .r9) (.mem {base := some .r11, disp := 16}), 4⟩),
   ([0x4d,0x85,0xc9], ⟨.bin .test .q (.reg .r9) (.reg .r9), 3⟩),
   ([0x75,0x06], ⟨.jcc .ne (6), 2⟩),
   ([0x41,0xb9,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .r9) (.imm 1), 6⟩),
   ([0x4c,0x89,0xc0], ⟨.mov .q (.reg .rax) (.reg .r8), 3⟩),
   ([0x31,0xd2], ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩),
   ([0x49,0xf7,0xf1], ⟨.muldiv .div .q (.reg .r9), 3⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x79,0x17], ⟨.jcc .ns (23), 2⟩),
   ([0x48,0x89,0xc1], ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩),
   ([0x83,0xe1,0x01], ⟨.bin .and .d (.reg .rcx) (.imm 1), 3⟩),
   ([0x48,0xd1,0xe8], ⟨.shift .shr .q (.reg .rax) (.imm8 1), 3⟩),
   ([0x48,0x09,0xc8], ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0xf2,0x48,0x0f,0x2a,0xc0], ⟨.vcvtsi2 true true .x0 .rax, 5⟩),
   ([0xf2,0x0f,0x58,0xc0], ⟨.varith .add .q .x0 .x0, 4⟩),
   ([0xeb,0x05], ⟨.jmp (.rel (5)), 2⟩),
   ([0xf2,0x48,0x0f,0x2a,0xc0], ⟨.vcvtsi2 true true .x0 .rax, 5⟩),
   ([0xf2,0x41,0x0f,0x10,0x4b,0x18], ⟨.vmovsld .q .x1 {base := some .r11, disp := 24}, 6⟩),
   ([0x66,0x0f,0x2e,0xc1], ⟨.vcomis false .q .x0 .x1, 4⟩),
   ([0x7a,0x08], ⟨.jcc .p (8), 2⟩),
   ([0x75,0x0c], ⟨.jcc .ne (12), 2⟩),
   ([0x66,0x0f,0x56,0xc1], ⟨.vbin .orpd .x0 .x1, 4⟩),
   ([0xeb,0x0a], ⟨.jmp (.rel (10)), 2⟩),
   ([0xf2,0x0f,0x58,0xc1], ⟨.varith .add .q .x0 .x1, 4⟩),
   ([0xeb,0x04], ⟨.jmp (.rel (4)), 2⟩),
   ([0xf2,0x0f,0x5d,0xc1], ⟨.vminmax false .q .x0 .x1, 4⟩),
   ([0xf2,0x41,0x0f,0x10,0x63,0x08], ⟨.vmovsld .q .x4 {base := some .r11, disp := 8}, 6⟩),
   ([0xf2,0x0f,0x59,0xc4], ⟨.varith .mul .q .x0 .x4, 4⟩),
   ([0xf2,0x0f,0x58,0xd0], ⟨.varith .add .q .x2 .x0, 4⟩),
   ([0x4d,0x3b,0x43,0x58], ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .r11, disp := 88}), 4⟩),
   ([0x76,0x28], ⟨.jcc .be (40), 2⟩),
   ([0xf2,0x41,0x0f,0x10,0x42,0x20], ⟨.vmovsld .q .x0 {base := some .r10, disp := 32}, 6⟩),
   ([0xf2,0x41,0x0f,0x10,0x4b,0x48], ⟨.vmovsld .q .x1 {base := some .r11, disp := 72}, 6⟩),
   ([0x66,0x0f,0x2e,0xc8], ⟨.vcomis false .q .x1 .x0, 4⟩),
   ([0x76,0x16], ⟨.jcc .be (22), 2⟩),
   ([0xf2,0x0f,0x5c,0xc8], ⟨.varith .sub .q .x1 .x0, 4⟩),
   ([0xf2,0x0f,0x59,0xc9], ⟨.varith .mul .q .x1 .x1, 4⟩),
   ([0xf2,0x41,0x0f,0x10,0x63,0x38], ⟨.vmovsld .q .x4 {base := some .r11, disp := 56}, 6⟩),
   ([0xf2,0x0f,0x59,0xcc], ⟨.varith .mul .q .x1 .x4, 4⟩),
   ([0xf2,0x0f,0x58,0xd1], ⟨.varith .add .q .x2 .x1, 4⟩),
   ([0xf2,0x41,0x0f,0x10,0x42,0x18], ⟨.vmovsld .q .x0 {base := some .r10, disp := 24}, 6⟩),
   ([0xf2,0x41,0x0f,0x10,0x63,0x20], ⟨.vmovsld .q .x4 {base := some .r11, disp := 32}, 6⟩),
   ([0xf2,0x0f,0x59,0xc4], ⟨.varith .mul .q .x0 .x4, 4⟩),
   ([0xf2,0x0f,0x58,0xd0], ⟨.varith .add .q .x2 .x0, 4⟩),
   ([0xf2,0x41,0x0f,0x10,0x42,0x28], ⟨.vmovsld .q .x0 {base := some .r10, disp := 40}, 6⟩),
   ([0xf2,0x41,0x0f,0x10,0x63,0x68], ⟨.vmovsld .q .x4 {base := some .r11, disp := 104}, 6⟩),
   ([0xf2,0x0f,0x59,0xc4], ⟨.varith .mul .q .x0 .x4, 4⟩),
   ([0xf2,0x0f,0x58,0xd0], ⟨.varith .add .q .x2 .x0, 4⟩),
   ([0xf2,0x41,0x0f,0x10,0x42,0x30], ⟨.vmovsld .q .x0 {base := some .r10, disp := 48}, 6⟩),
   ([0xf2,0x0f,0x59,0xc0], ⟨.varith .mul .q .x0 .x0, 4⟩),
   ([0xf2,0x41,0x0f,0x10,0x63,0x78], ⟨.vmovsld .q .x4 {base := some .r11, disp := 120}, 6⟩),
   ([0xf2,0x0f,0x59,0xc4], ⟨.varith .mul .q .x0 .x4, 4⟩),
   ([0xf2,0x0f,0x58,0xd0], ⟨.varith .add .q .x2 .x0, 4⟩),
   ([0xf2,0x41,0x0f,0x10,0x23], ⟨.vmovsld .q .x4 {base := some .r11}, 5⟩),
   ([0xf2,0x0f,0x59,0xd4], ⟨.varith .mul .q .x2 .x4, 4⟩),
   ([0xf2,0x0f,0x10,0x44,0x24,0x20], ⟨.vmovsld .q .x0 {base := some .rsp, disp := 32}, 6⟩),
   ([0xf2,0x0f,0x58,0xc2], ⟨.varith .add .q .x0 .x2, 4⟩),
   ([0xf2,0x0f,0x11,0x44,0x24,0x20], ⟨.vmovsst .q {base := some .rsp, disp := 32} .x0, 6⟩),
   ([0x49,0xff,0xc4], ⟨.un .inc .q (.reg .r12), 3⟩),
   ([0xe9,0x55,0xfe,0xff,0xff], ⟨.jmp (.rel (-427)), 5⟩),
   ([0xf2,0x0f,0x10,0x44,0x24,0x20], ⟨.vmovsld .q .x0 {base := some .rsp, disp := 32}, 6⟩),
   ([0xf2,0x41,0x0f,0x10,0x8f,0x10,0x04,0x00,0x00], ⟨.vmovsld .q .x1 {base := some .r15, disp := 1040}, 9⟩),
   ([0x66,0x0f,0x57,0xd2], ⟨.vbin .xorpd .x2 .x2, 4⟩),
   ([0x66,0x0f,0x2e,0xca], ⟨.vcomis false .q .x1 .x2, 4⟩),
   ([0x76,0x21], ⟨.jcc .be (33), 2⟩),
   ([0xf2,0x41,0x0f,0x10,0x9f,0x10,0x04,0x00,0x00], ⟨.vmovsld .q .x3 {base := some .r15, disp := 1040}, 9⟩),
   ([0x66,0x0f,0x2e,0xc3], ⟨.vcomis false .q .x0 .x3, 4⟩),
   ([0x7a,0x08], ⟨.jcc .p (8), 2⟩),
   ([0x75,0x0c], ⟨.jcc .ne (12), 2⟩),
   ([0x66,0x0f,0x56,0xc3], ⟨.vbin .orpd .x0 .x3, 4⟩),
   ([0xeb,0x0a], ⟨.jmp (.rel (10)), 2⟩),
   ([0xf2,0x0f,0x58,0xc3], ⟨.varith .add .q .x0 .x3, 4⟩),
   ([0xeb,0x04], ⟨.jmp (.rel (4)), 2⟩),
   ([0xf2,0x0f,0x5d,0xc3], ⟨.vminmax false .q .x0 .x3, 4⟩),
   ([0xf2,0x0f,0x10,0x4b,0x78], ⟨.vmovsld .q .x1 {base := some .rbx, disp := 120}, 5⟩),
   ([0xf2,0x41,0x0f,0x10,0xa7,0xe0,0x03,0x00,0x00], ⟨.vmovsld .q .x4 {base := some .r15, disp := 992}, 9⟩),
   ([0xf2,0x0f,0x59,0xcc], ⟨.varith .mul .q .x1 .x4, 4⟩),
   ([0xf2,0x0f,0x58,0xc1], ⟨.varith .add .q .x0 .x1, 4⟩),
   ([0xf2,0x0f,0x11,0x44,0x24,0x20], ⟨.vmovsst .q {base := some .rsp, disp := 32} .x0, 6⟩),
   ([0x4c,0x89,0xff], ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x8d,0x73,0x60], ⟨.lea .q .rsi {base := some .rbx, disp := 96}, 4⟩),
   ([0x48,0x8d,0x54,0x24,0x28], ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩),
   ([0xe8,0x89,0x00,0x00,0x00], ⟨.call (.rel (137)), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0xf2,0x0f,0x10,0x44,0x24,0x20], ⟨.vmovsld .q .x0 {base := some .rsp, disp := 32}, 6⟩),
   ([0x49,0x8b,0x8f,0xf0,0x03,0x00,0x00], ⟨.mov .q (.reg .rcx) (.mem {base := some .r15, disp := 1008}), 7⟩),
   ([0x48,0x39,0xc8], ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0x76,0x1d], ⟨.jcc .be (29), 2⟩),
   ([0x48,0x29,0xc8], ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩),
   ([0xf2,0x48,0x0f,0x2a,0xc8], ⟨.vcvtsi2 true true .x1 .rax, 5⟩),
   ([0xf2,0x0f,0x59,0xc9], ⟨.varith .mul .q .x1 .x1, 4⟩),
   ([0xf2,0x41,0x0f,0x10,0xa7,0xe8,0x03,0x00,0x00], ⟨.vmovsld .q .x4 {base := some .r15, disp := 1000}, 9⟩),
   ([0xf2,0x0f,0x59,0xcc], ⟨.varith .mul .q .x1 .x4, 4⟩),
   ([0xf2,0x0f,0x58,0xc1], ⟨.varith .add .q .x0 .x1, 4⟩),
   ([0xf2,0x0f,0x10,0x8b,0x80,0x00,0x00,0x00], ⟨.vmovsld .q .x1 {base := some .rbx, disp := 128}, 8⟩),
   ([0xf2,0x41,0x0f,0x10,0x97,0x00,0x04,0x00,0x00], ⟨.vmovsld .q .x2 {base := some .r15, disp := 1024}, 9⟩),
   ([0x66,0x0f,0x2e,0xca], ⟨.vcomis false .q .x1 .x2, 4⟩),
   ([0x76,0x1f], ⟨.jcc .be (31), 2⟩),
   ([0xf2,0x0f,0x5c,0xca], ⟨.varith .sub .q .x1 .x2, 4⟩),
   ([0xf2,0x0f,0x59,0xc9], ⟨.varith .mul .q .x1 .x1, 4⟩),
   ([0xf2,0x41,0x0f,0x10,0xa7,0xf8,0x03,0x00,0x00], ⟨.vmovsld .q .x4 {base := some .r15, disp := 1016}, 9⟩),
   ([0xf2,0x0f,0x59,0xcc], ⟨.varith .mul .q .x1 .x4, 4⟩),
   ([0xf2,0x0f,0x58,0xc1], ⟨.varith .add .q .x0 .x1, 4⟩),
   ([0xeb,0x04], ⟨.jmp (.rel (4)), 2⟩),
   ([0x66,0x0f,0x57,0xc0], ⟨.vbin .xorpd .x0 .x0, 4⟩),
   ([0xf2,0x41,0x0f,0x11,0x06], ⟨.vmovsst .q {base := some .r14} .x0, 5⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x68], ⟨.bin .add .q (.reg .rsp) (.imm 104), 4⟩),
   ([0x41,0x5f], ⟨.pop .q (.reg .r15), 2⟩),
   ([0x41,0x5e], ⟨.pop .q (.reg .r14), 2⟩),
   ([0x41,0x5d], ⟨.pop .q (.reg .r13), 2⟩),
   ([0x41,0x5c], ⟨.pop .q (.reg .r12), 2⟩),
   ([0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   ([0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 30, 33, 37, 43, 51, 57, 60, 65, 68, 73, 78, 83, 88, 91, 94, 101, 104, 110, 113, 118, 123, 128, 131, 136, 141, 146, 151, 156, 161, 166, 169, 175, 178, 183, 186, 189, 194, 199, 204, 207, 212, 217, 222, 227, 232, 237, 242, 245, 250, 255, 260, 264, 271, 277, 281, 285, 289, 292, 294, 300, 303, 305, 308, 311, 313, 316, 319, 322, 325, 330, 334, 336, 341, 347, 351, 353, 355, 359, 361, 365, 367, 371, 377, 381, 385, 389, 391, 397, 403, 407, 409, 413, 417, 423, 427, 431, 437, 443, 447, 451, 457, 463, 467, 471, 477, 481, 487, 491, 495, 500, 504, 510, 514, 520, 523, 528, 534, 543, 547, 551, 553, 562, 566, 568, 570, 574, 576, 580, 582, 586, 591, 600, 604, 608, 614, 617, 621, 626, 631, 636, 642, 649, 652, 654, 657, 662, 666, 675, 679, 683, 691, 700, 704, 706, 710, 714, 723, 727, 731, 733, 737, 742, 744, 748, 750, 752, 754, 756, 757, 758]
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

end Libp2p.PeerScore.X86_64
