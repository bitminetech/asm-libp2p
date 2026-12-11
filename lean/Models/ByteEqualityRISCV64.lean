import Models.CopyRISCV64

noncomputable section

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions
abbrev Site := Libp2p.VarintLength.RISCV64.Site
abbrev Machine := Libp2p.VarintLength.RISCV64.Machine
abbrev Encoding := Libp2p.VarintLength.RISCV64.Encoding
open Libp2p.VarintLength.RISCV64 (encodingAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨4, .base 0x00853303, .LOAD (8, r 10, r 6, false, 8), .LOAD (8, r 10, r 6, false, 8)⟩,
   ⟨8, .base 0x0462ee63, .BTYPE (92, r 6, r 5, .BLTU), .BTYPE (92, r 6, r 5, .BLTU)⟩,
   ⟨12, .base 0x406282b3, .RTYPE (r 6, r 5, r 5, .SUB), .RTYPE (r 6, r 5, r 5, .SUB)⟩,
   ⟨16, .base 0x02053383, .LOAD (32, r 10, r 7, false, 8), .LOAD (32, r 10, r 7, false, 8)⟩,
   ⟨20, .base 0x0472e863, .BTYPE (80, r 7, r 5, .BLTU), .BTYPE (80, r 7, r 5, .BLTU)⟩,
   ⟨24, .compressed 0x959a, .C_ADD (r 11, r 6), .RTYPE (r 6, r 11, r 11, .ADD)⟩,
   ⟨26, .base 0x01053283, .LOAD (16, r 10, r 5, false, 8), .LOAD (16, r 10, r 5, false, 8)⟩,
   ⟨30, .base 0x01853303, .LOAD (24, r 10, r 6, false, 8), .LOAD (24, r 10, r 6, false, 8)⟩,
   ⟨34, .base 0x0462e163, .BTYPE (66, r 6, r 5, .BLTU), .BTYPE (66, r 6, r 5, .BLTU)⟩,
   ⟨38, .base 0x406282b3, .RTYPE (r 6, r 5, r 5, .SUB), .RTYPE (r 6, r 5, r 5, .SUB)⟩,
   ⟨42, .base 0x0272ed63, .BTYPE (58, r 7, r 5, .BLTU), .BTYPE (58, r 7, r 5, .BLTU)⟩,
   ⟨46, .compressed 0x961a, .C_ADD (r 12, r 6), .RTYPE (r 6, r 12, r 12, .ADD)⟩,
   ⟨48, .compressed 0x4281, .C_LI (0, r 5), .ITYPE (0, r 0, r 5, .ADDI)⟩,
   ⟨50, .compressed 0x4301, .C_LI (0, r 6), .ITYPE (0, r 0, r 6, .ADDI)⟩,
   ⟨52, .compressed 0x4e01, .C_LI (0, r 28), .ITYPE (0, r 0, r 28, .ADDI)⟩,
   ⟨54, .base 0x00038e63, .BTYPE (28, r 0, r 7, .BEQ), .BTYPE (28, r 0, r 7, .BEQ)⟩,
   ⟨58, .base 0x0005c283, .LOAD (0, r 11, r 5, true, 1), .LOAD (0, r 11, r 5, true, 1)⟩,
   ⟨62, .base 0x00064303, .LOAD (0, r 12, r 6, true, 1), .LOAD (0, r 12, r 6, true, 1)⟩,
   ⟨66, .base 0x0062c2b3, .RTYPE (r 6, r 5, r 5, .XOR), .RTYPE (r 6, r 5, r 5, .XOR)⟩,
   ⟨70, .base 0x005e6e33, .RTYPE (r 5, r 28, r 28, .OR), .RTYPE (r 5, r 28, r 28, .OR)⟩,
   ⟨74, .compressed 0x0585, .C_ADDI (1, r 11), .ITYPE (1, r 11, r 11, .ADDI)⟩,
   ⟨76, .compressed 0x0605, .C_ADDI (1, r 12), .ITYPE (1, r 12, r 12, .ADDI)⟩,
   ⟨78, .compressed 0x13fd, .C_ADDI (-1, r 7), .ITYPE (-1, r 7, r 7, .ADDI)⟩,
   ⟨80, .compressed 0xb7dd, .C_J 2035, .JAL (2097126, r 0)⟩,
   ⟨82, .base 0x001e3e13, .ITYPE (1, r 28, r 28, .SLTIU), .ITYPE (1, r 28, r 28, .SLTIU)⟩,
   ⟨86, .base 0x01c6b023, .STORE (0, r 28, r 13, 8), .STORE (0, r 28, r 13, 8)⟩,
   ⟨90, .compressed 0x4281, .C_LI (0, r 5), .ITYPE (0, r 0, r 5, .ADDI)⟩,
   ⟨92, .compressed 0x4301, .C_LI (0, r 6), .ITYPE (0, r 0, r 6, .ADDI)⟩,
   ⟨94, .compressed 0x4e01, .C_LI (0, r 28), .ITYPE (0, r 0, r 28, .ADDI)⟩,
   ⟨96, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨98, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨100, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨102, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap fun site => site.encoding.bytes

theorem image_encodings :
    sites.map (fun site => encodingAt image site.offset) = sites.map (fun site => some site.encoding) := by
  decide +kernel

abbrev retireDecoded := Libp2p.Copy.RISCV64.retireDecoded

def siteAt (i : Fin 34) : Site := sites[i.val]
def sitePC (base : BitVec 64) (i : Fin 34) : BitVec 64 := base + BitVec.ofNat 64 (siteAt i).offset

def sequentialTarget (base : BitVec 64) (i : Fin 34) : BitVec 64 :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

/-- The aligned compressed return fetch can read two bytes past the symbol. -/
def executableExtent : Nat := 106

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Index := Fin 34

/-- A single live Sail fetch, decode and retirement from the linked image. -/
structure Fetched (base : BitVec 64) (i : Index) (s t : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC base i)
  fetched : (fetch ()).run s =
    .ok (Libp2p.VarintLength.RISCV64.Encoding.fetchResult (siteAt i).encoding) s
  decoded : (Libp2p.VarintLength.RISCV64.Encoding.decode (siteAt i).encoding).run s =
    .ok (siteAt i).instr s
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t

end Libp2p.ByteEquality.RISCV64
