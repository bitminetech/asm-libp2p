import X86.Semantics

namespace Libp2p.VarintLength.X86_64

open X86

/-- Instruction image built by the pinned toolchain for the local x86-64 leaf.
Artifact correspondence is a separate obligation. -/
def image : List UInt8 :=
  [0x48, 0x8b, 0x17, 0xb8, 0x01, 0x00, 0x00, 0x00,
   0x48, 0x81, 0xfa, 0x80, 0x00, 0x00, 0x00, 0x72, 0x09,
   0x48, 0xc1, 0xea, 0x07, 0x48, 0xff, 0xc0, 0xeb, 0xee,
   0x48, 0x89, 0x06, 0x31, 0xc0, 0xc3]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x17 :: _ => some ⟨.mov .q (.reg .rdx) (.mem { base := some .rdi }), 3⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | 0x48 :: 0x81 :: 0xfa :: 0x80 :: 0x00 :: 0x00 :: 0x00 :: _ =>
      some ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩
  | 0x72 :: displacement :: _ => some ⟨.jcc .b (displacement.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0xc1 :: 0xea :: amount :: _ => some ⟨.shift .shr .q (.reg .rdx) (.imm8 amount.toBitVec), 4⟩
  | 0x48 :: 0xff :: 0xc0 :: _ => some ⟨.un .inc .q (.reg .rax), 3⟩
  | 0xeb :: displacement :: _ => some ⟨.jmp (.rel (displacement.toBitVec.signExtend 64)), 2⟩
  | 0x48 :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.mov .q (.reg .rdx) (.mem { base := some .rdi }), 3⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.imm 128), 7⟩,
   ⟨.jcc .b 9, 2⟩,
   ⟨.shift .shr .q (.reg .rdx) (.imm8 7), 4⟩,
   ⟨.un .inc .q (.reg .rax), 3⟩,
   ⟨.jmp (.rel (-18)), 2⟩,
   ⟨.mov .q (.mem { base := some .rsi }) (.reg .rax), 3⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 3, 8, 15, 17, 21, 24, 26, 29, 31]

theorem image_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel

end Libp2p.VarintLength.X86_64
