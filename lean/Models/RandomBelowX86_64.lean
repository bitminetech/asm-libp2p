import Models.MplexHeaderX86_64
import UpstreamSHA.Models.X86SHA256Image
import Reference.RandomBelow

namespace Libp2p.RandomBelow.X86_64

open X86
open MplexHeader.X86_64 (rel32)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev Relocation := BitVec 32

def draw (base : Val) (imm : Relocation) := base + 17 + imm.signExtend 64

def linux : Relocation := 4294966799

def image (imm : Relocation) : List UInt8 :=
  [0x48, 0x83, 0xec, 0x28, 0x48, 0x89, 0x74, 0x24, 0x20, 0x48, 0x89, 0xe6, 0xe8, UInt8.ofBitVec (imm.extractLsb' 0 8), UInt8.ofBitVec (imm.extractLsb' 8 8), UInt8.ofBitVec (imm.extractLsb' 16 8), UInt8.ofBitVec (imm.extractLsb' 24 8), 0x48, 0x8b, 0x74, 0x24, 0x20, 0x48, 0x8b, 0x14, 0x24, 0x48, 0x8b, 0x0e, 0x49, 0xc7, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x49, 0xc7, 0xc1, 0x40, 0x00, 0x00, 0x00, 0x49, 0x89, 0xd2, 0x49, 0xc1, 0xea, 0x3f, 0x48, 0x01, 0xd2, 0x4d, 0x01, 0xc0, 0x4d, 0x01, 0xd0, 0x4d, 0x89, 0xc2, 0x49, 0x29, 0xca, 0x4d, 0x0f, 0x43, 0xc2, 0x49, 0x83, 0xe9, 0x01, 0x75, 0xe0, 0x4c, 0x89, 0x06, 0x48, 0x83, 0xc4, 0x28, 0xc3]

def instructions (imm : Relocation) : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩,
   ⟨.call (.rel (imm.signExtend 64)), 5⟩,
   ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 32}), 5⟩,
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩,
   ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩,
   ⟨.mov .q (.reg .r8) (.imm 0), 7⟩,
   ⟨.mov .q (.reg .r9) (.imm 64), 7⟩,
   ⟨.mov .q (.reg .r10) (.reg .rdx), 3⟩,
   ⟨.shift .shr .q (.reg .r10) (.imm8 63), 4⟩,
   ⟨.bin .add .q (.reg .rdx) (.reg .rdx), 3⟩,
   ⟨.bin .add .q (.reg .r8) (.reg .r8), 3⟩,
   ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩,
   ⟨.mov .q (.reg .r10) (.reg .r8), 3⟩,
   ⟨.bin .sub .q (.reg .r10) (.reg .rcx), 3⟩,
   ⟨.cmov .ae .q .r8 (.reg .r10), 4⟩,
   ⟨.bin .sub .q (.reg .r9) (.imm 1), 4⟩,
   ⟨.jcc .ne (-32), 2⟩,
   ⟨.mov .q (.mem {base := some .rsi}) (.reg .r8), 3⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 4, 9, 12, 17, 22, 26, 29, 36, 43, 46, 50, 53, 56, 59, 62, 65, 69, 73, 75, 78, 82]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: 0x28 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 0x48 :: 0x89 :: 0x74 :: 0x24 :: 0x20 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rsi), 5⟩
  | 0x48 :: 0x89 :: 0xe6 :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (rel32 a b c d)), 5⟩
  | 0x48 :: 0x8b :: 0x74 :: 0x24 :: 0x20 :: _ => some ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 32}), 5⟩
  | 0x48 :: 0x8b :: 0x14 :: 0x24 :: _ => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩
  | 0x48 :: 0x8b :: 0x0e :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩
  | 0x49 :: 0xc7 :: 0xc0 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .r8) (.imm 0), 7⟩
  | 0x49 :: 0xc7 :: 0xc1 :: 0x40 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .r9) (.imm 64), 7⟩
  | 0x49 :: 0x89 :: 0xd2 :: _ => some ⟨.mov .q (.reg .r10) (.reg .rdx), 3⟩
  | 0x49 :: 0xc1 :: 0xea :: 0x3f :: _ => some ⟨.shift .shr .q (.reg .r10) (.imm8 63), 4⟩
  | 0x48 :: 0x01 :: 0xd2 :: _ => some ⟨.bin .add .q (.reg .rdx) (.reg .rdx), 3⟩
  | 0x4d :: 0x01 :: 0xc0 :: _ => some ⟨.bin .add .q (.reg .r8) (.reg .r8), 3⟩
  | 0x4d :: 0x01 :: 0xd0 :: _ => some ⟨.bin .add .q (.reg .r8) (.reg .r10), 3⟩
  | 0x4d :: 0x89 :: 0xc2 :: _ => some ⟨.mov .q (.reg .r10) (.reg .r8), 3⟩
  | 0x49 :: 0x29 :: 0xca :: _ => some ⟨.bin .sub .q (.reg .r10) (.reg .rcx), 3⟩
  | 0x4d :: 0x0f :: 0x43 :: 0xc2 :: _ => some ⟨.cmov .ae .q .r8 (.reg .r10), 4⟩
  | 0x49 :: 0x83 :: 0xe9 :: 0x01 :: _ => some ⟨.bin .sub .q (.reg .r9) (.imm 1), 4⟩
  | 0x75 :: 0xe0 :: _ => some ⟨.jcc .ne (-32), 2⟩
  | 0x4c :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (.mem {base := some .rsi}) (.reg .r8), 3⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x28 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

private theorem join_bytes (word : BitVec 32) :
    word.extractLsb' 24 8 ++ word.extractLsb' 16 8 ++ word.extractLsb' 8 8 ++
      word.extractLsb' 0 8 = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split <;> rename_i h0
  · simp [h0]
  · split <;> rename_i h1
    · simp only [h1, decide_true, Bool.true_and]
      congr 1
      omega
    · split <;> rename_i h2
      · simp only [h2, decide_true, Bool.true_and]
        congr 1
        omega
      · simp only [show bit - 8 - 8 - 8 < 8 by omega, decide_true, Bool.true_and]
        congr 1
        omega


theorem image_decode (imm : Relocation) :
    offsets.map (fun offset => decode ((image imm).drop offset)) = (instructions imm).map some := by
  simp only [offsets, image, instructions, List.map_cons, List.map_nil, List.drop, decode, rel32, join_bytes]

end Libp2p.RandomBelow.X86_64
