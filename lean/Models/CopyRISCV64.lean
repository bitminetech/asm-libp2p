import Models.VarintLengthRISCV64

noncomputable section

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions
abbrev Site := Libp2p.VarintLength.RISCV64.Site
abbrev Machine := Libp2p.VarintLength.RISCV64.Machine
abbrev Encoding := Libp2p.VarintLength.RISCV64.Encoding
open Libp2p.VarintLength.RISCV64 (encodingAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x02853283, .LOAD (40, r 10, r 5, false, 8), .LOAD (40, r 10, r 5, false, 8)⟩,
   ⟨4, .base 0x02053303, .LOAD (32, r 10, r 6, false, 8), .LOAD (32, r 10, r 6, false, 8)⟩,
   ⟨8, .base 0x01053e83, .LOAD (16, r 10, r 29, false, 8), .LOAD (16, r 10, r 29, false, 8)⟩,
   ⟨12, .base 0x086ee163, .BTYPE (130, r 6, r 29, .BLTU), .BTYPE (130, r 6, r 29, .BLTU)⟩,
   ⟨16, .base 0x406e8eb3, .RTYPE (r 6, r 29, r 29, .SUB), .RTYPE (r 6, r 29, r 29, .SUB)⟩,
   ⟨20, .base 0x065eed63, .BTYPE (122, r 5, r 29, .BLTU), .BTYPE (122, r 5, r 29, .BLTU)⟩,
   ⟨24, .base 0x01853383, .LOAD (24, r 10, r 7, false, 8), .LOAD (24, r 10, r 7, false, 8)⟩,
   ⟨28, .base 0x00853e83, .LOAD (8, r 10, r 29, false, 8), .LOAD (8, r 10, r 29, false, 8)⟩,
   ⟨32, .base 0x00053e03, .LOAD (0, r 10, r 28, false, 8), .LOAD (0, r 10, r 28, false, 8)⟩,
   ⟨36, .base 0x020e0063, .BTYPE (32, r 0, r 28, .BEQ), .BTYPE (32, r 0, r 28, .BEQ)⟩,
   ⟨40, .compressed 0x4f05, .C_LI (1, r 30), .ITYPE (1, r 0, r 30, .ADDI)⟩,
   ⟨42, .base 0x07ee1463, .BTYPE (104, r 30, r 28, .BNE), .BTYPE (104, r 30, r 28, .BNE)⟩,
   ⟨46, .base 0x060e9263, .BTYPE (100, r 0, r 29, .BNE), .BTYPE (100, r 0, r 29, .BNE)⟩,
   ⟨50, .base 0x0063f663, .BTYPE (12, r 6, r 7, .BGEU), .BTYPE (12, r 6, r 7, .BGEU)⟩,
   ⟨54, .base 0x40730f33, .RTYPE (r 7, r 6, r 30, .SUB), .RTYPE (r 7, r 6, r 30, .SUB)⟩,
   ⟨58, .base 0x045f6c63, .BTYPE (88, r 5, r 30, .BLTU), .BTYPE (88, r 5, r 30, .BLTU)⟩,
   ⟨62, .compressed 0x85b2, .C_MV (r 11, r 12), .RTYPE (r 12, r 0, r 11, .ADD)⟩,
   ⟨64, .base 0x01053e83, .LOAD (16, r 10, r 29, false, 8), .LOAD (16, r 10, r 29, false, 8)⟩,
   ⟨68, .base 0x047ee563, .BTYPE (74, r 7, r 29, .BLTU), .BTYPE (74, r 7, r 29, .BLTU)⟩,
   ⟨72, .base 0x407e8eb3, .RTYPE (r 7, r 29, r 29, .SUB), .RTYPE (r 7, r 29, r 29, .SUB)⟩,
   ⟨76, .base 0x045ee163, .BTYPE (66, r 5, r 29, .BLTU), .BTYPE (66, r 5, r 29, .BLTU)⟩,
   ⟨80, .compressed 0x959e, .C_ADD (r 11, r 7), .RTYPE (r 7, r 11, r 11, .ADD)⟩,
   ⟨82, .compressed 0x961a, .C_ADD (r 12, r 6), .RTYPE (r 6, r 12, r 12, .ADD)⟩,
   ⟨84, .base 0x00c5eeb3, .RTYPE (r 12, r 11, r 29, .OR), .RTYPE (r 12, r 11, r 29, .OR)⟩,
   ⟨88, .base 0x007efe93, .ITYPE (7, r 29, r 29, .ANDI), .ITYPE (7, r 29, r 29, .ANDI)⟩,
   ⟨92, .base 0x000e9d63, .BTYPE (26, r 0, r 29, .BNE), .BTYPE (26, r 0, r 29, .BNE)⟩,
   ⟨96, .compressed 0x4ea1, .C_LI (8, r 29), .ITYPE (8, r 0, r 29, .ADDI)⟩,
   ⟨98, .base 0x01d2ea63, .BTYPE (20, r 29, r 5, .BLTU), .BTYPE (20, r 29, r 5, .BLTU)⟩,
   ⟨102, .base 0x0005bf03, .LOAD (0, r 11, r 30, false, 8), .LOAD (0, r 11, r 30, false, 8)⟩,
   ⟨106, .base 0x01e63023, .STORE (0, r 30, r 12, 8), .STORE (0, r 30, r 12, 8)⟩,
   ⟨110, .compressed 0x05a1, .C_ADDI (8, r 11), .ITYPE (8, r 11, r 11, .ADDI)⟩,
   ⟨112, .compressed 0x0621, .C_ADDI (8, r 12), .ITYPE (8, r 12, r 12, .ADDI)⟩,
   ⟨114, .compressed 0x12e1, .C_ADDI (-8, r 5), .ITYPE (-8, r 5, r 5, .ADDI)⟩,
   ⟨116, .compressed 0xb7fd, .C_J 2039, .JAL (2097134, r 0)⟩,
   ⟨118, .base 0x00028a63, .BTYPE (20, r 0, r 5, .BEQ), .BTYPE (20, r 0, r 5, .BEQ)⟩,
   ⟨122, .base 0x0005cf03, .LOAD (0, r 11, r 30, true, 1), .LOAD (0, r 11, r 30, true, 1)⟩,
   ⟨126, .base 0x01e60023, .STORE (0, r 30, r 12, 1), .STORE (0, r 30, r 12, 1)⟩,
   ⟨130, .compressed 0x0585, .C_ADDI (1, r 11), .ITYPE (1, r 11, r 11, .ADDI)⟩,
   ⟨132, .compressed 0x0605, .C_ADDI (1, r 12), .ITYPE (1, r 12, r 12, .ADDI)⟩,
   ⟨134, .compressed 0x12fd, .C_ADDI (-1, r 5), .ITYPE (-1, r 5, r 5, .ADDI)⟩,
   ⟨136, .compressed 0xb7fd, .C_J 2039, .JAL (2097134, r 0)⟩,
   ⟨138, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨140, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨142, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨144, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨146, .compressed 0x4509, .C_LI (2, r 10), .ITYPE (2, r 0, r 10, .ADDI)⟩,
   ⟨148, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap fun site => site.encoding.bytes

theorem image_encodings :
    sites.map (fun site => encodingAt image site.offset) = sites.map (fun site => some site.encoding) := by
  decide +kernel

abbrev put := Discv5.RISCV64.LinuxRAM.put

def expand : instruction → Option ExecutionResult
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | inst => Libp2p.VarintLength.RISCV64.expand inst

def executeScalar : instruction → SailM ExecutionResult
  | .RTYPE (right, left, dst, op) => execute_RTYPE right left dst op
  | inst => Libp2p.VarintLength.RISCV64.executeScalar inst

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeLeaf i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def siteAt (i : Fin 47) : Site := sites[i.val]
def sitePC (base : BitVec 64) (i : Fin 47) : BitVec 64 := base + BitVec.ofNat 64 (siteAt i).offset

def sequentialTarget (base : BitVec 64) (i : Fin 47) : BitVec 64 :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

/-- The aligned compressed return fetch can read two bytes past the symbol. -/
def executableExtent : Nat := 152

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

abbrev Index := Fin 47

/-- A single live Sail fetch, decode and retirement from the linked image. -/
structure Fetched (base : BitVec 64) (i : Index) (s t : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC base i)
  fetched : (fetch ()).run s =
    .ok (Libp2p.VarintLength.RISCV64.Encoding.fetchResult (siteAt i).encoding) s
  decoded : (Libp2p.VarintLength.RISCV64.Encoding.decode (siteAt i).encoding).run s =
    .ok (siteAt i).instr s
  retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t

end Libp2p.Copy.RISCV64
