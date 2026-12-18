import Requirements.QResetX86_64Equal
import Requirements.QEventX86_64Equal
import Requirements.StreamHandleX86_64Equal
import Requirements.QRoom
import Requirements.ChunkTakeX86_64Equal
import X86.Semantics

namespace Libp2p.QuicEmit.X86_64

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
   ([0x48,0x83,0xec,0x48], ⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x49,0x89,0xff], ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩),
   ([0x49,0x89,0xd5], ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩),
   ([0x48,0x8b,0x1e], ⟨.mov .q (.reg .rbx) (.mem {base := some .rsi}), 3⟩),
   ([0x48,0x8b,0x6e,0x08], ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩),
   ([0x4c,0x01,0xfd], ⟨.bin .add .q (.reg .rbp) (.reg .r15), 3⟩),
   ([0x48,0x8b,0x45,0x18], ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 24}), 4⟩),
   ([0x48,0x89,0x04,0x24], ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x45,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rbp, disp := 16}), 4⟩),
   ([0x48,0x89,0x44,0x24,0x08], ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rax), 5⟩),
   ([0x48,0xf7,0x04,0x24,0x20,0x00,0x00,0x00], ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 32), 8⟩),
   ([0x74,0x32], ⟨.jcc .e 50, 2⟩),
   ([0x48,0x83,0x7c,0x24,0x08,0x00], ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 6⟩),
   ([0x74,0x1d], ⟨.jcc .e 29, 2⟩),
   ([0x49,0x8b,0xbf,0xe0,0x05,0x00,0x00], ⟨.mov .q (.reg .rdi) (.mem {base := some .r15, disp := 1504}), 7⟩),
   ([0x4c,0x01,0xff], ⟨.bin .add .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x08], ⟨.lea .q .rsi {base := some .rsp, disp := 8}, 5⟩),
   ([0xe8,0x8b,0x82,0xff,0xff], ⟨.call (.rel (-32117)), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f,0x85,0x67,0x02,0x00,0x00], ⟨.jcc .ne 615, 6⟩),
   ([0x48,0x81,0x0c,0x24,0x00,0x01,0x00,0x00], ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 256), 8⟩),
   ([0xe9,0x56,0x02,0x00,0x00], ⟨.jmp (.rel (598)), 5⟩),
   ([0x48,0xf7,0x04,0x24,0x02,0x00,0x00,0x00], ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 2), 8⟩),
   ([0x0f,0x84,0x82,0x00,0x00,0x00], ⟨.jcc .e 130, 6⟩),
   ([0xbf,0x03,0x00,0x00,0x00], ⟨.mov .d (.reg .rdi) (.imm 3), 5⟩),
   ([0xbe,0x20,0x00,0x00,0x00], ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩),
   ([0x49,0x8b,0xbf,0xe0,0x05,0x00,0x00], ⟨.mov .q (.reg .rdi) (.mem {base := some .r15, disp := 1504}), 7⟩),
   ([0x4c,0x01,0xff], ⟨.bin .add .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x20], ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x30], ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩),
   ([0xe8,0x9a,0x81,0xff,0xff], ⟨.call (.rel (-32358)), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75,0x11], ⟨.jcc .ne 17, 2⟩),
   ([0x49,0x8b,0x87,0xe0,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 1504}), 7⟩),
   ([0x4c,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩),
   ([0x48,0x03,0x44,0x24,0x30], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0xeb,0x02], ⟨.jmp (.rel (2)), 2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f,0x84,0xfe,0x01,0x00,0x00], ⟨.jcc .e 510, 6⟩),
   ([0x49,0x89,0xc4], ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩),
   ([0x49,0x89,0x5c,0x24,0x10], ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rbx), 5⟩),
   ([0x48,0x89,0xe8], ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩),
   ([0x4c,0x29,0xf8], ⟨.bin .sub .q (.reg .rax) (.reg .r15), 3⟩),
   ([0x48,0x89,0x44,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩),
   ([0x4c,0x89,0xff], ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x28], ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x30], ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩),
   ([0xe8,0x04,0xc8,0xfe,0xff], ⟨.call (.rel (-79868)), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x30], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0x49,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩),
   ([0x48,0x83,0x24,0x24,0xfd], ⟨.bin .and .q (.mem {base := some .rsp}) (.imm (-3)), 5⟩),
   ([0x48,0x83,0x7c,0x24,0x08,0x00], ⟨.bin .cmp .q (.mem {base := some .rsp, disp := 8}) (.imm 0), 6⟩),
   ([0x0f,0x84,0xba,0x01,0x00,0x00], ⟨.jcc .e 442, 6⟩),
   ([0x48,0x8b,0x4d,0x58], ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 88}), 4⟩),
   ([0x48,0x83,0xf9,0xff], ⟨.bin .cmp .q (.reg .rcx) (.imm (-1)), 4⟩),
   ([0x0f,0x84,0x2c,0x01,0x00,0x00], ⟨.jcc .e 300, 6⟩),
   ([0x49,0x8b,0x87,0x08,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 1288}), 7⟩),
   ([0x48,0x2b,0x85,0x68,0x01,0x00,0x00], ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rbp, disp := 360}), 7⟩),
   ([0x0f,0x86,0x98,0x01,0x00,0x00], ⟨.jcc .be 408, 6⟩),
   ([0x49,0x8b,0x54,0x0f,0x08], ⟨.mov .q (.reg .rdx) (.mem {base := some .r15, index := some .rcx, disp := 8}), 5⟩),
   ([0x49,0x2b,0x54,0x0f,0x10], ⟨.bin .sub .q (.reg .rdx) (.mem {base := some .r15, index := some .rcx, disp := 16}), 5⟩),
   ([0x48,0x39,0xd0], ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩),
   ([0x48,0x0f,0x47,0xc2], ⟨.cmov .a .q .rax (.reg .rdx), 4⟩),
   ([0xba,0x00,0x40,0x00,0x00], ⟨.mov .d (.reg .rdx) (.imm 16384), 5⟩),
   ([0x48,0x39,0xd0], ⟨.bin .cmp .q (.reg .rax) (.reg .rdx), 3⟩),
   ([0x48,0x0f,0x47,0xc2], ⟨.cmov .a .q .rax (.reg .rdx), 4⟩),
   ([0x48,0x89,0x44,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩),
   ([0x49,0x8b,0xbf,0xe0,0x05,0x00,0x00], ⟨.mov .q (.reg .rdi) (.mem {base := some .r15, disp := 1504}), 7⟩),
   ([0x4c,0x01,0xff], ⟨.bin .add .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x20], ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩),
   ([0xe8,0xc1,0x80,0xff,0xff], ⟨.call (.rel (-32575)), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x20], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩),
   ([0x48,0x83,0xf8,0x28], ⟨.bin .cmp .q (.reg .rax) (.imm 40), 4⟩),
   ([0x0f,0x86,0x57,0x01,0x00,0x00], ⟨.jcc .be 343, 6⟩),
   ([0x48,0x83,0xe8,0x28], ⟨.bin .sub .q (.reg .rax) (.imm 40), 4⟩),
   ([0x48,0x8b,0x4c,0x24,0x10], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x39,0xc1], ⟨.bin .cmp .q (.reg .rcx) (.reg .rax), 3⟩),
   ([0x48,0x0f,0x47,0xc8], ⟨.cmov .a .q .rcx (.reg .rax), 4⟩),
   ([0x48,0x89,0x4c,0x24,0x10], ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rcx), 5⟩),
   ([0x48,0x8d,0x71,0x27], ⟨.lea .q .rsi {base := some .rcx, disp := 39}, 4⟩),
   ([0x48,0x83,0xe6,0xf8], ⟨.bin .and .q (.reg .rsi) (.imm (-8)), 4⟩),
   ([0xbf,0x04,0x00,0x00,0x00], ⟨.mov .d (.reg .rdi) (.imm 4), 5⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩),
   ([0x49,0x8b,0xbf,0xe0,0x05,0x00,0x00], ⟨.mov .q (.reg .rdi) (.mem {base := some .r15, disp := 1504}), 7⟩),
   ([0x4c,0x01,0xff], ⟨.bin .add .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x20], ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x30], ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩),
   ([0xe8,0x8d,0x80,0xff,0xff], ⟨.call (.rel (-32627)), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75,0x11], ⟨.jcc .ne 17, 2⟩),
   ([0x49,0x8b,0x87,0xe0,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 1504}), 7⟩),
   ([0x4c,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩),
   ([0x48,0x03,0x44,0x24,0x30], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0xeb,0x02], ⟨.jmp (.rel (2)), 2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x0f,0x84,0xf1,0x00,0x00,0x00], ⟨.jcc .e 241, 6⟩),
   ([0x49,0x89,0xc4], ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩),
   ([0x48,0x8b,0x44,0x24,0x08], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x49,0x89,0x44,0x24,0x10], ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x49,0x89,0x44,0x24,0x18], ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩),
   ([0x48,0x89,0xef], ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩),
   ([0x49,0x8d,0x74,0x24,0x20], ⟨.lea .q .rsi {base := some .r12, disp := 32}, 5⟩),
   ([0x48,0x8b,0x54,0x24,0x10], ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x8b,0x47,0x58], ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 88}), 4⟩),
   ([0x4c,0x29,0xff], ⟨.bin .sub .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x89,0x44,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩),
   ([0x48,0x89,0x54,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩),
   ([0x48,0x89,0x7c,0x24,0x30], ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0xf2], ⟨.mov .q (.reg .rdx) (.reg .rsi), 3⟩),
   ([0x48,0x83,0xe6,0x07], ⟨.bin .and .q (.reg .rsi) (.imm 7), 4⟩),
   ([0x48,0x89,0x74,0x24,0x38], ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩),
   ([0x48,0x83,0xe2,0xf8], ⟨.bin .and .q (.reg .rdx) (.imm (-8)), 4⟩),
   ([0x4c,0x89,0xff], ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x20], ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩),
   ([0xe8,0xb5,0xeb,0xfe,0xff], ⟨.call (.rel (-70731)), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x28], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩),
   ([0x48,0x8b,0x44,0x24,0x10], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩),
   ([0x48,0x01,0x85,0x68,0x01,0x00,0x00], ⟨.bin .add .q (.mem {base := some .rbp, disp := 360}) (.reg .rax), 7⟩),
   ([0xe9,0xc6,0xfe,0xff,0xff], ⟨.jmp (.rel (-314)), 5⟩),
   ([0x48,0xf7,0x04,0x24,0x08,0x00,0x00,0x00], ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 8), 8⟩),
   ([0x74,0x62], ⟨.jcc .e 98, 2⟩),
   ([0x48,0xf7,0x04,0x24,0x10,0x00,0x00,0x00], ⟨.bin .test .q (.mem {base := some .rsp}) (.imm 16), 8⟩),
   ([0x75,0x58], ⟨.jcc .ne 88, 2⟩),
   ([0xbf,0x05,0x00,0x00,0x00], ⟨.mov .d (.reg .rdi) (.imm 5), 5⟩),
   ([0xbe,0x18,0x00,0x00,0x00], ⟨.mov .d (.reg .rsi) (.imm 24), 5⟩),
   ([0x48,0x89,0x7c,0x24,0x20], ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdi), 5⟩),
   ([0x48,0x89,0x74,0x24,0x28], ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rsi), 5⟩),
   ([0x49,0x8b,0xbf,0xe0,0x05,0x00,0x00], ⟨.mov .q (.reg .rdi) (.mem {base := some .r15, disp := 1504}), 7⟩),
   ([0x4c,0x01,0xff], ⟨.bin .add .q (.reg .rdi) (.reg .r15), 3⟩),
   ([0x48,0x8d,0x74,0x24,0x20], ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩),
   ([0x48,0x8d,0x54,0x24,0x30], ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩),
   ([0xe8,0xbe,0x7f,0xff,0xff], ⟨.call (.rel (-32834)), 5⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x75,0x11], ⟨.jcc .ne 17, 2⟩),
   ([0x49,0x8b,0x87,0xe0,0x05,0x00,0x00], ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 1504}), 7⟩),
   ([0x4c,0x01,0xf8], ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩),
   ([0x48,0x03,0x44,0x24,0x30], ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 48}), 5⟩),
   ([0xeb,0x02], ⟨.jmp (.rel (2)), 2⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x85,0xc0], ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩),
   ([0x74,0x26], ⟨.jcc .e 38, 2⟩),
   ([0x48,0x8b,0x4c,0x24,0x08], ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩),
   ([0x48,0x89,0x48,0x10], ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .rcx), 4⟩),
   ([0x48,0x83,0x0c,0x24,0x10], ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 16), 5⟩),
   ([0x48,0x8b,0x04,0x24], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩),
   ([0x83,0xe0,0x50], ⟨.bin .and .d (.reg .rax) (.imm 80), 3⟩),
   ([0x83,0xf8,0x50], ⟨.bin .cmp .d (.reg .rax) (.imm 80), 3⟩),
   ([0x75,0x08], ⟨.jcc .ne 8, 2⟩),
   ([0x48,0x81,0x0c,0x24,0x00,0x01,0x00,0x00], ⟨.bin .or .q (.mem {base := some .rsp}) (.imm 256), 8⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0xeb,0x05], ⟨.jmp (.rel (5)), 2⟩),
   ([0xb8,0x01,0x00,0x00,0x00], ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   ([0x49,0x89,0x45,0x00], ⟨.mov .q (.mem {base := some .r13}) (.reg .rax), 4⟩),
   ([0x48,0x8b,0x04,0x24], ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩),
   ([0x48,0x89,0x45,0x18], ⟨.mov .q (.mem {base := some .rbp, disp := 24}) (.reg .rax), 4⟩),
   ([0x31,0xc0], ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   ([0x48,0x83,0xc4,0x48], ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩),
   ([0x41,0x5f], ⟨.pop .q (.reg .r15), 2⟩),
   ([0x41,0x5e], ⟨.pop .q (.reg .r14), 2⟩),
   ([0x41,0x5d], ⟨.pop .q (.reg .r13), 2⟩),
   ([0x41,0x5c], ⟨.pop .q (.reg .r12), 2⟩),
   ([0x5d], ⟨.pop .q (.reg .rbp), 1⟩),
   ([0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
   ([0xc3], ⟨.ret, 1⟩)]

def image : List UInt8 := sites.flatMap Prod.fst

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 27, 30, 34, 38, 42, 47, 55, 57, 63, 65, 72, 75, 80, 85, 88, 94, 102, 107, 115, 121, 126, 131, 136, 141, 148, 151, 156, 161, 166, 169, 171, 178, 181, 186, 188, 190, 193, 199, 202, 207, 210, 213, 218, 221, 226, 231, 236, 241, 246, 251, 257, 263, 267, 271, 277, 284, 291, 297, 302, 307, 310, 314, 319, 322, 326, 331, 338, 341, 346, 351, 356, 360, 366, 370, 375, 378, 382, 387, 391, 395, 400, 405, 410, 417, 420, 425, 430, 435, 438, 440, 447, 450, 455, 457, 459, 462, 468, 471, 476, 481, 486, 491, 494, 499, 504, 508, 511, 516, 521, 526, 529, 533, 538, 542, 545, 550, 555, 560, 565, 572, 577, 585, 587, 595, 597, 602, 607, 612, 617, 624, 627, 632, 637, 642, 645, 647, 654, 657, 662, 664, 666, 669, 671, 676, 680, 685, 689, 692, 695, 697, 705, 707, 709, 714, 718, 722, 726, 728, 732, 734, 736, 738, 740, 741, 742]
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

end Libp2p.QuicEmit.X86_64
