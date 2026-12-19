import Models.MplexHeaderX86_64
import UpstreamSHA.Models.X86SHA256Image
import Reference.Shuffle

namespace Libp2p.Shuffle.X86_64

open X86
open MplexHeader.X86_64 (rel32)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev Relocation := BitVec 32

def draw (base : Val) (imm : Relocation) := base + 57 + imm.signExtend 64

def linux : Relocation := 4294901735

def image (imm : Relocation) : List UInt8 :=
  [0x48, 0x83, 0xec, 0x28, 0x48, 0x8b, 0x06, 0x48, 0x8b, 0x4e, 0x08, 0x48, 0x8d, 0x04, 0x87, 0x48, 0x89, 0x54, 0x24, 0x08, 0x48, 0x89, 0x44, 0x24, 0x10, 0x48, 0x83, 0xf9, 0x01, 0x76, 0x3a, 0x48, 0x89, 0x0c, 0x24, 0x48, 0x83, 0xe9, 0x01, 0x48, 0x89, 0x4c, 0x24, 0x18, 0x48, 0x8b, 0x7c, 0x24, 0x08, 0x48, 0x89, 0xe6, 0xe8, UInt8.ofBitVec (imm.extractLsb' 0 8), UInt8.ofBitVec (imm.extractLsb' 8 8), UInt8.ofBitVec (imm.extractLsb' 16 8), UInt8.ofBitVec (imm.extractLsb' 24 8), 0x48, 0x8b, 0x14, 0x24, 0x48, 0x8b, 0x44, 0x24, 0x10, 0x48, 0x8b, 0x4c, 0x24, 0x18, 0x44, 0x8b, 0x04, 0x90, 0x44, 0x8b, 0x0c, 0x88, 0x44, 0x89, 0x0c, 0x90, 0x44, 0x89, 0x04, 0x88, 0xeb, 0xc0, 0x48, 0xc7, 0xc0, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x28, 0xc3]

def instructions (imm : Relocation) : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩,
   ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩,
   ⟨.lea .q .rax {base := some .rdi, index := some .rax, scale := .s4}, 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdx), 5⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩,
   ⟨.jcc .be 58, 2⟩,
   ⟨.mov .q (.mem {base := some .rsp}) (.reg .rcx), 4⟩,
   ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩,
   ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩,
   ⟨.call (.rel (imm.signExtend 64)), 5⟩,
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩,
   ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩,
   ⟨.mov .d (.reg .r8) (.mem {base := some .rax, index := some .rdx, scale := .s4}), 4⟩,
   ⟨.mov .d (.reg .r9) (.mem {base := some .rax, index := some .rcx, scale := .s4}), 4⟩,
   ⟨.mov .d (.mem {base := some .rax, index := some .rdx, scale := .s4}) (.reg .r9), 4⟩,
   ⟨.mov .d (.mem {base := some .rax, index := some .rcx, scale := .s4}) (.reg .r8), 4⟩,
   ⟨.jmp (.rel (-64)), 2⟩,
   ⟨.mov .q (.reg .rax) (.imm 0), 7⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 4, 7, 11, 15, 20, 25, 29, 31, 35, 39, 44, 49, 52, 57, 61, 66, 71, 75, 79, 83, 87, 89, 96, 100]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: 0x28 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩
  | 0x48 :: 0x8b :: 0x06 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
  | 0x48 :: 0x8b :: 0x4e :: 0x08 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 0x48 :: 0x8d :: 0x04 :: 0x87 :: _ => some ⟨.lea .q .rax {base := some .rdi, index := some .rax, scale := .s4}, 4⟩
  | 0x48 :: 0x89 :: 0x54 :: 0x24 :: 0x08 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdx), 5⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rax), 5⟩
  | 0x48 :: 0x83 :: 0xf9 :: 0x01 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.imm 1), 4⟩
  | 0x76 :: 0x3a :: _ => some ⟨.jcc .be 58, 2⟩
  | 0x48 :: 0x89 :: 0x0c :: 0x24 :: _ => some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rcx), 4⟩
  | 0x48 :: 0x83 :: 0xe9 :: 0x01 :: _ => some ⟨.bin .sub .q (.reg .rcx) (.imm 1), 4⟩
  | 0x48 :: 0x89 :: 0x4c :: 0x24 :: 0x18 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rcx), 5⟩
  | 0x48 :: 0x8b :: 0x7c :: 0x24 :: 0x08 :: _ => some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 8}), 5⟩
  | 0x48 :: 0x89 :: 0xe6 :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rsp), 3⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (rel32 a b c d)), 5⟩
  | 0x48 :: 0x8b :: 0x14 :: 0x24 :: _ => some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x10 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩
  | 0x48 :: 0x8b :: 0x4c :: 0x24 :: 0x18 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 24}), 5⟩
  | 0x44 :: 0x8b :: 0x04 :: 0x90 :: _ => some ⟨.mov .d (.reg .r8) (.mem {base := some .rax, index := some .rdx, scale := .s4}), 4⟩
  | 0x44 :: 0x8b :: 0x0c :: 0x88 :: _ => some ⟨.mov .d (.reg .r9) (.mem {base := some .rax, index := some .rcx, scale := .s4}), 4⟩
  | 0x44 :: 0x89 :: 0x0c :: 0x90 :: _ => some ⟨.mov .d (.mem {base := some .rax, index := some .rdx, scale := .s4}) (.reg .r9), 4⟩
  | 0x44 :: 0x89 :: 0x04 :: 0x88 :: _ => some ⟨.mov .d (.mem {base := some .rax, index := some .rcx, scale := .s4}) (.reg .r8), 4⟩
  | 0xeb :: 0xc0 :: _ => some ⟨.jmp (.rel (-64)), 2⟩
  | 0x48 :: 0xc7 :: 0xc0 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (.imm 0), 7⟩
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

end Libp2p.Shuffle.X86_64
