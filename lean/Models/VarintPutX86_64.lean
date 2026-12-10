import X86.Semantics

namespace Libp2p.VarintPut.X86_64
open X86

/-- Candidate instruction bytes from the Linux object; artifact correspondence
    and the adequacy of this explicit decoder are separate obligations. -/
def image : List UInt8 :=
  [0x48,0x8b,0x17,0x48,0xc7,0x46,0x08,0x00,0x00,0x00,0x00,
   0x48,0xc7,0x46,0x10,0x00,0x00,0x00,0x00,0x48,0x8d,0x4e,0x08,
   0x48,0x81,0xfa,0x80,0x00,0x00,0x00,0x72,0x12,0x89,0xd0,
   0x0d,0x80,0x00,0x00,0x00,0x88,0x01,0x48,0xff,0xc1,
   0x48,0xc1,0xea,0x07,0xeb,0xe5,0x88,0x11,0x48,0xff,0xc1,
   0x48,0x29,0xf1,0x48,0x83,0xe9,0x08,0x48,0x89,0x0e,0x31,0xc0,0xc3]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x17 :: _ => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩
  | 0x48 :: 0xc7 :: 0x46 :: d :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.mov .q (.mem {base := some .rsi, disp := d.toBitVec.signExtend 64}) (.imm 0), 8⟩
  | 0x48 :: 0x8d :: 0x4e :: 0x08 :: _ => some ⟨.lea .q .rcx {base := some .rsi, disp := 8}, 4⟩
  | 0x48 :: 0x81 :: 0xfa :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩
  | 0x72 :: d :: _ => some ⟨.jcc .b (d.toBitVec.signExtend 64), 2⟩
  | 0x89 :: 0xd0 :: _ => some ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩
  | 0x0d :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .or .d (.reg .rax) (.imm 128), 5⟩
  | 0x88 :: 0x01 :: _ => some ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩
  | 0x48 :: 0xff :: 0xc1 :: _ => some ⟨.un .inc .q (.reg .rcx), 3⟩
  | 0x48 :: 0xc1 :: 0xea :: 0x07 :: _ => some ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩
  | 0xeb :: d :: _ => some ⟨.jmp (.rel (d.toBitVec.signExtend 64)), 2⟩
  | 0x88 :: 0x11 :: _ => some ⟨.mov .b (.mem {base := some .rcx}) (.reg .rdx), 2⟩
  | 0x48 :: 0x29 :: 0xf1 :: _ => some ⟨.bin .sub .q (.reg .rcx) (.reg .rsi), 3⟩
  | 0x48 :: 0x83 :: 0xe9 :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩
  | 0x48 :: 0x89 :: 0x0e :: _ => some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def offsets : List Nat := [0,3,11,19,23,30,32,34,39,41,44,48,50,52,55,58,62,65,67]

def instructions : List Instr :=
  [⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}), 3⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 0), 8⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.imm 0), 8⟩,
   ⟨.lea .q .rcx {base := some .rsi, disp := 8}, 4⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩, ⟨.jcc .b 18, 2⟩,
   ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩, ⟨.bin .or .d (.reg .rax) (.imm 128), 5⟩,
   ⟨.mov .b (.mem {base := some .rcx}) (.reg .rax), 2⟩, ⟨.un .inc .q (.reg .rcx), 3⟩,
   ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩, ⟨.jmp (.rel (-27)), 2⟩,
   ⟨.mov .b (.mem {base := some .rcx}) (.reg .rdx), 2⟩, ⟨.un .inc .q (.reg .rcx), 3⟩,
   ⟨.bin .sub .q (.reg .rcx) (.reg .rsi), 3⟩, ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi}) (.reg .rcx), 3⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩]

theorem image_decode : offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel

end Libp2p.VarintPut.X86_64
