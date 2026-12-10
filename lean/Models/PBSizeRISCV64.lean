import Models.VarintLengthRISCV64

noncomputable section

namespace Libp2p.PBSize.RISCV64

open LeanRV64D LeanRV64D.Functions
abbrev Site := Libp2p.VarintLength.RISCV64.Site
abbrev Machine := Libp2p.VarintLength.RISCV64.Machine
abbrev Encoding := Libp2p.VarintLength.RISCV64.Encoding
open Libp2p.VarintLength.RISCV64 (encodingAt)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨4, .base 0x0005b303, .LOAD (0, r 11, r 6, false, 8), .LOAD (0, r 11, r 6, false, 8)⟩,
   ⟨8, .compressed 0x028e, .C_SLLI (3, r 5), .SHIFTIOP (3, r 5, r 5, .SLLI)⟩,
   ⟨10, .base 0x0022e293, .ITYPE (2, r 5, r 5, .ORI), .ITYPE (2, r 5, r 5, .ORI)⟩,
   ⟨14, .compressed 0x839a, .C_MV (r 7, r 6), .RTYPE (r 6, r 0, r 7, .ADD)⟩,
   ⟨16, .compressed 0x4e09, .C_LI (2, r 28), .ITYPE (2, r 0, r 28, .ADDI)⟩,
   ⟨18, .base 0x08000e93, .ITYPE (128, r 0, r 29, .ADDI), .ITYPE (128, r 0, r 29, .ADDI)⟩,
   ⟨22, .base 0x01d2e663, .BTYPE (12, r 29, r 5, .BLTU), .BTYPE (12, r 29, r 5, .BLTU)⟩,
   ⟨26, .base 0x0072d293, .SHIFTIOP (7, r 5, r 5, .SRLI), .SHIFTIOP (7, r 5, r 5, .SRLI)⟩,
   ⟨30, .compressed 0x0e05, .C_ADDI (1, r 28), .ITYPE (1, r 28, r 28, .ADDI)⟩,
   ⟨32, .compressed 0xbfdd, .C_J 2043, .JAL (2097142, r 0)⟩,
   ⟨34, .base 0x01d3e663, .BTYPE (12, r 29, r 7, .BLTU), .BTYPE (12, r 29, r 7, .BLTU)⟩,
   ⟨38, .base 0x0073d393, .SHIFTIOP (7, r 7, r 7, .SRLI), .SHIFTIOP (7, r 7, r 7, .SRLI)⟩,
   ⟨42, .compressed 0x0e05, .C_ADDI (1, r 28), .ITYPE (1, r 28, r 28, .ADDI)⟩,
   ⟨44, .compressed 0xbfdd, .C_J 2043, .JAL (2097142, r 0)⟩,
   ⟨46, .base 0x01c302b3, .RTYPE (r 28, r 6, r 5, .ADD), .RTYPE (r 28, r 6, r 5, .ADD)⟩,
   ⟨50, .base 0x0062e663, .BTYPE (12, r 6, r 5, .BLTU), .BTYPE (12, r 6, r 5, .BLTU)⟩,
   ⟨54, .base 0x00563023, .STORE (0, r 5, r 12, 8), .STORE (0, r 5, r 12, 8)⟩,
   ⟨58, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨60, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨62, .compressed 0x4515, .C_LI (5, r 10), .ITYPE (5, r 0, r 10, .ADDI)⟩,
   ⟨64, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap fun site => site.encoding.bytes

theorem image_encodings :
    sites.map (fun site => encodingAt image site.offset) = sites.map (fun site => some site.encoding) := by
  decide +kernel

abbrev put := Discv5.RISCV64.LinuxRAM.put

def expand : instruction → Option ExecutionResult
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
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

def siteAt (i : Fin 22) : Site := sites[i.val]
def sitePC (base : BitVec 64) (i : Fin 22) : BitVec 64 := base + BitVec.ofNat 64 (siteAt i).offset

def sequentialTarget (base : BitVec 64) (i : Fin 22) : BitVec 64 :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

/-- The aligned compressed return fetch can read two bytes past the symbol. -/
def executableExtent : Nat := 68

def ImageMapped (mapping : Discv5.RISCV64.LinuxRAM.LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

end Libp2p.PBSize.RISCV64
