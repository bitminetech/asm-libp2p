import Models.MplexHeaderX86_64
import UpstreamSHA.Models.X86SHA256Image
import Reference.NsMixHash

namespace Libp2p.NsMixHash.X86_64

open X86
open MplexHeader.X86_64 (rel32)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev Relocation := BitVec 32

def sha (base : Val) (imm : Relocation) := base + 40 + imm.signExtend 64

def linux : Relocation := 133848
def calleeImage := Crypto.X86_64.image.toList

def image (imm : Relocation) : List UInt8 :=
  [0x48, 0x83, 0xec, 0x08, 0x48, 0x8b, 0x06, 0x48, 0x89, 0x47, 0x18, 0x48, 0x8b, 0x46, 0x08, 0x48, 0x89, 0x47, 0x20, 0x48, 0x8b, 0x46, 0x10, 0x48, 0x89, 0x47, 0x28, 0x48, 0x8b, 0x46, 0x18, 0x48, 0x89, 0x47, 0x30, 0xe8, UInt8.ofBitVec (imm.extractLsb' 0 8), UInt8.ofBitVec (imm.extractLsb' 8 8), UInt8.ofBitVec (imm.extractLsb' 16 8), UInt8.ofBitVec (imm.extractLsb' 24 8), 0x48, 0x83, 0xc4, 0x08, 0xc3]

def instructions (imm : Relocation) : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 0}), 3⟩,
   ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩,
   ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩,
   ⟨.mov .q (.mem {base := some .rdi, disp := 40}) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}), 4⟩,
   ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩,
   ⟨.call (.rel (imm.signExtend 64)), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 4, 7, 11, 15, 19, 23, 27, 31, 35, 40, 44]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
  | 0x48 :: 0x8b :: 0x06 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 0}), 3⟩
  | 0x48 :: 0x89 :: 0x47 :: 0x18 :: _ => some ⟨.mov .q (.mem {base := some .rdi, disp := 24}) (.reg .rax), 4⟩
  | 0x48 :: 0x8b :: 0x46 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 8}), 4⟩
  | 0x48 :: 0x89 :: 0x47 :: 0x20 :: _ => some ⟨.mov .q (.mem {base := some .rdi, disp := 32}) (.reg .rax), 4⟩
  | 0x48 :: 0x8b :: 0x46 :: 0x10 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 16}), 4⟩
  | 0x48 :: 0x89 :: 0x47 :: 0x28 :: _ => some ⟨.mov .q (.mem {base := some .rdi, disp := 40}) (.reg .rax), 4⟩
  | 0x48 :: 0x8b :: 0x46 :: 0x18 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 24}), 4⟩
  | 0x48 :: 0x89 :: 0x47 :: 0x30 :: _ => some ⟨.mov .q (.mem {base := some .rdi, disp := 48}) (.reg .rax), 4⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (rel32 a b c d)), 5⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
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

end Libp2p.NsMixHash.X86_64
