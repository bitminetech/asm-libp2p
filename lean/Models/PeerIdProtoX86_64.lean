import Models.MplexHeaderX86_64
import UpstreamSHA.Models.X86SHA256Image
import Reference.PeerIdProto

namespace Libp2p.PeerIdProto.X86_64

open X86
open MplexHeader.X86_64 (rel32)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

abbrev Relocation := BitVec 32

def sha (base : Val) (imm : Relocation) := base + 95 + imm.signExtend 64

def linux : Relocation := 60465
def calleeImage := Crypto.X86_64.image.toList

def image (imm : Relocation) : List UInt8 :=
  [0x48, 0x83, 0xec, 0x08, 0x48, 0x8b, 0x47, 0x10, 0x48, 0x83, 0xf8, 0x2a, 0x77, 0x3b, 0x48, 0xc1, 0xe0, 0x38, 0x48, 0x89, 0x06, 0x48, 0x8b, 0x47, 0x18, 0x48, 0x89, 0x46, 0x08, 0x48, 0x8b, 0x47, 0x20, 0x48, 0x89, 0x46, 0x10, 0x48, 0x8b, 0x47, 0x28, 0x48, 0x89, 0x46, 0x18, 0x48, 0x8b, 0x47, 0x30, 0x48, 0x89, 0x46, 0x20, 0x48, 0x8b, 0x47, 0x38, 0x48, 0x89, 0x46, 0x28, 0x48, 0x8b, 0x47, 0x40, 0x48, 0x89, 0x46, 0x30, 0x31, 0xc0, 0xeb, 0x16, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x12, 0x20, 0x48, 0x89, 0x06, 0x48, 0x83, 0xc6, 0x08, 0xe8, UInt8.ofBitVec (imm.extractLsb' 0 8), UInt8.ofBitVec (imm.extractLsb' 8 8), UInt8.ofBitVec (imm.extractLsb' 16 8), UInt8.ofBitVec (imm.extractLsb' 24 8), 0x48, 0x83, 0xc4, 0x08, 0xc3]

def instructions (imm : Relocation) : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩,
   ⟨.bin .cmp .q (.reg .rax) (.imm 42), 4⟩,
   ⟨.jcc .a 59, 2⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 56), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 32}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 40}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 32}) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 56}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 40}) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 64}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 48}) (.reg .rax), 4⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.jmp (.rel 22), 2⟩,
   ⟨.mov .q (.reg .rax) (.imm 0x2012000000000000), 10⟩,
   ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩,
   ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩,
   ⟨.call (.rel (imm.signExtend 64)), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 4, 8, 12, 14, 18, 21, 25, 29, 33, 37, 41, 45, 49, 53, 57, 61, 65, 69, 71, 73, 83, 86, 90, 95, 99]

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xec :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x10 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩
  | 0x48 :: 0x83 :: 0xf8 :: 0x2a :: _ => some ⟨.bin .cmp .q (.reg .rax) (.imm 42), 4⟩
  | 0x77 :: 0x3b :: _ => some ⟨.jcc .a 59, 2⟩
  | 0x48 :: 0xc1 :: 0xe0 :: 0x38 :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 56), 4⟩
  | 0x48 :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x18 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x08 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rax), 4⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x20 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 32}), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x10 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x28 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 40}), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x18 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax), 4⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x30 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 48}), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x20 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 32}) (.reg .rax), 4⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x38 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 56}), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x28 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 40}) (.reg .rax), 4⟩
  | 0x48 :: 0x8b :: 0x47 :: 0x40 :: _ => some ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 64}), 4⟩
  | 0x48 :: 0x89 :: 0x46 :: 0x30 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 48}) (.reg .rax), 4⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xeb :: 0x16 :: _ => some ⟨.jmp (.rel 22), 2⟩
  | 0x48 :: 0xb8 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: 0x12 :: 0x20 :: _ => some ⟨.mov .q (.reg .rax) (.imm 0x2012000000000000), 10⟩
  | 0x48 :: 0x83 :: 0xc6 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩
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

end Libp2p.PeerIdProto.X86_64
