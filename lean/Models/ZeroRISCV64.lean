import Models.CopyRISCV64

noncomputable section

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions
abbrev Site := Libp2p.VarintLength.RISCV64.Site
abbrev Machine := Libp2p.VarintLength.RISCV64.Machine
abbrev Encoding := Libp2p.VarintLength.RISCV64.Encoding
open Libp2p.VarintLength.RISCV64 (encodingAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨4, .base 0x00853303, .LOAD (8, r 10, r 6, false, 8), .LOAD (8, r 10, r 6, false, 8)⟩,
   ⟨8, .base 0x0262ee63, .BTYPE (60, r 6, r 5, .BLTU), .BTYPE (60, r 6, r 5, .BLTU)⟩,
   ⟨12, .base 0x406282b3, .RTYPE (r 6, r 5, r 5, .SUB), .RTYPE (r 6, r 5, r 5, .SUB)⟩,
   ⟨16, .base 0x01053383, .LOAD (16, r 10, r 7, false, 8), .LOAD (16, r 10, r 7, false, 8)⟩,
   ⟨20, .base 0x0272e863, .BTYPE (48, r 7, r 5, .BLTU), .BTYPE (48, r 7, r 5, .BLTU)⟩,
   ⟨24, .compressed 0x959a, .C_ADD (r 11, r 6), .RTYPE (r 6, r 11, r 11, .ADD)⟩,
   ⟨26, .base 0x00737313, .ITYPE (7, r 6, r 6, .ANDI), .ITYPE (7, r 6, r 6, .ANDI)⟩,
   ⟨30, .base 0x00031a63, .BTYPE (20, r 0, r 6, .BNE), .BTYPE (20, r 0, r 6, .BNE)⟩,
   ⟨34, .compressed 0x42a1, .C_LI (8, r 5), .ITYPE (8, r 0, r 5, .ADDI)⟩,
   ⟨36, .base 0x0053e763, .BTYPE (14, r 5, r 7, .BLTU), .BTYPE (14, r 5, r 7, .BLTU)⟩,
   ⟨40, .base 0x0005b023, .STORE (0, r 0, r 11, 8), .STORE (0, r 0, r 11, 8)⟩,
   ⟨44, .compressed 0x05a1, .C_ADDI (8, r 11), .ITYPE (8, r 11, r 11, .ADDI)⟩,
   ⟨46, .compressed 0x13e1, .C_ADDI (-8, r 7), .ITYPE (-8, r 7, r 7, .ADDI)⟩,
   ⟨48, .compressed 0xbfd5, .C_J 2042, .JAL (2097140, r 0)⟩,
   ⟨50, .base 0x00038763, .BTYPE (14, r 0, r 7, .BEQ), .BTYPE (14, r 0, r 7, .BEQ)⟩,
   ⟨54, .base 0x00058023, .STORE (0, r 0, r 11, 1), .STORE (0, r 0, r 11, 1)⟩,
   ⟨58, .compressed 0x0585, .C_ADDI (1, r 11), .ITYPE (1, r 11, r 11, .ADDI)⟩,
   ⟨60, .compressed 0x13fd, .C_ADDI (-1, r 7), .ITYPE (-1, r 7, r 7, .ADDI)⟩,
   ⟨62, .compressed 0xbfd5, .C_J 2042, .JAL (2097140, r 0)⟩,
   ⟨64, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨66, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨68, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨70, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap fun site => site.encoding.bytes

theorem image_encodings :
    sites.map (fun site => encodingAt image site.offset) = sites.map (fun site => some site.encoding) := by
  decide +kernel

abbrev retireDecoded := Libp2p.Copy.RISCV64.retireDecoded

def siteAt (i : Fin 24) : Site := sites[i.val]
def sitePC (base : BitVec 64) (i : Fin 24) : BitVec 64 := base + BitVec.ofNat 64 (siteAt i).offset

def sequentialTarget (base : BitVec 64) (i : Fin 24) : BitVec 64 :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

/-- The aligned compressed return fetch can read two bytes past the symbol. -/
def executableExtent : Nat := 74

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Index := Fin 24

/-- A single live Sail fetch, decode and retirement from the linked image. -/
structure Fetched (base : BitVec 64) (i : Index) (s t : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC base i)
  fetched : (fetch ()).run s =
    .ok (Libp2p.VarintLength.RISCV64.Encoding.fetchResult (siteAt i).encoding) s
  decoded : (Libp2p.VarintLength.RISCV64.Encoding.decode (siteAt i).encoding).run s =
    .ok (siteAt i).instr s
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t

end Libp2p.Zero.RISCV64
