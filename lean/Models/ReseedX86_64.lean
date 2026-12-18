import Models.MplexHeaderX86_64
import UpstreamSHA.Models.X86SHA256Image
import Reference.Reseed

namespace Libp2p.Reseed.X86_64

open X86
open MplexHeader.X86_64 (rel32)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev Relocation := BitVec 32

def sha (base : Val) (imm : Relocation) := base + 108 + imm.signExtend 64

def linux : Relocation := 139556
def calleeImage := Crypto.X86_64.image.toList

def image (imm : Relocation) : List UInt8 :=
  [0x48, 0x83, 0xec, 0x58, 0x48, 0xc7, 0x04, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x44, 0x24, 0x08, 0x18, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x44, 0x24, 0x10, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x06, 0x48, 0x89, 0x44, 0x24, 0x18, 0x48, 0x8b, 0x46, 0x08, 0x48, 0x89, 0x44, 0x24, 0x20, 0x48, 0x8b, 0x46, 0x10, 0x48, 0x89, 0x44, 0x24, 0x28, 0x48, 0x8b, 0x46, 0x18, 0x48, 0x89, 0x44, 0x24, 0x30, 0x48, 0x8b, 0x07, 0x48, 0x89, 0x44, 0x24, 0x38, 0x48, 0x8b, 0x47, 0x08, 0x48, 0x89, 0x44, 0x24, 0x40, 0x48, 0x8b, 0x47, 0x10, 0x48, 0x89, 0x44, 0x24, 0x48, 0x48, 0x8b, 0x47, 0x18, 0x48, 0x89, 0x44, 0x24, 0x50, 0x48, 0x89, 0xe7, 0xe8, UInt8.ofBitVec (imm.extractLsb' 0 8), UInt8.ofBitVec (imm.extractLsb' 8 8), UInt8.ofBitVec (imm.extractLsb' 16 8), UInt8.ofBitVec (imm.extractLsb' 24 8), 0x48, 0x83, 0xc4, 0x58, 0xc3]

def instructions (imm : Relocation) : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 0}) (.imm 88), 8⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 24), 9⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 64), 9⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 0}), 3⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0}), 3⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩,
   ⟨.call (.rel (imm.signExtend 64)), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 4, 12, 21, 30, 33, 38, 42, 47, 51, 56, 60, 65, 68, 73, 77, 82, 86, 91, 95, 100, 103, 108, 112]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: 0x58 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩
  | 0x48 :: 0xc7 :: 0x04 :: 0x24 :: 0x58 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 0}) (.imm 88), 8⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x08 :: 0x18 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 24), 9⟩
  | 0x48 :: 0xc7 :: 0x44 :: 0x24 :: 0x10 :: 0x40 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 64), 9⟩
  | 0x48 :: 0x8b :: 0x06 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 0}), 3⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x18 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩
  | 0x48 :: 0x8b :: 0x46 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x20 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩
  | 0x48 :: 0x8b :: 0x46 :: 0x10 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x28 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩
  | 0x48 :: 0x8b :: 0x46 :: 0x18 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}), 4⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x30 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩
  | 0x48 :: 0x8b :: 0x07 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0}), 3⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x38 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x40 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x10 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x48 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x18 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x50 :: _ => some ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩
  | 0x48 :: 0x89 :: 0xe7 :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (rel32 a b c d)), 5⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x58 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩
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

end Libp2p.Reseed.X86_64
