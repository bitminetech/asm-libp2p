import Models.ByteComparisonRISCV64
import Models.QEventRISCV64
import Models.StreamHandleRISCV64

noncomputable section

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Encoding Site Machine)

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .compressed 0x7139, .C_ADDI16SP (-4), .ITYPE (-64, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xf806, .C_SDSP (6, r 1), .STORE (48, r 1, r 2, 8)⟩,
   ⟨4, .base 0x00063283, .LOAD (0, r 12, r 5, false, 8), .LOAD (0, r 12, r 5, false, 8)⟩,
   ⟨8, .base 0x0006b023, .STORE (0, r 0, r 13, 8), .STORE (0, r 0, r 13, 8)⟩,
   ⟨12, .base 0x08000313, .ITYPE (128, r 0, r 6, .ADDI), .ITYPE (128, r 0, r 6, .ADDI)⟩,
   ⟨16, .base 0x02536663, .BTYPE (44, r 5, r 6, .BLTU), .BTYPE (44, r 5, r 6, .BLTU)⟩,
   ⟨20, .base 0x01053303, .LOAD (16, r 10, r 6, false, 8), .LOAD (16, r 10, r 6, false, 8)⟩,
   ⟨24, .base 0x00853383, .LOAD (8, r 10, r 7, false, 8), .LOAD (8, r 10, r 7, false, 8)⟩,
   ⟨28, .base 0x406383b3, .RTYPE (r 6, r 7, r 7, .SUB), .RTYPE (r 6, r 7, r 7, .SUB)⟩,
   ⟨32, .base 0x08800e13, .ITYPE (136, r 0, r 28, .ADDI), .ITYPE (136, r 0, r 28, .ADDI)⟩,
   ⟨36, .compressed 0xe072, .C_SDSP (0, r 28), .STORE (0, r 28, r 2, 8)⟩,
   ⟨38, .compressed 0xe41a, .C_SDSP (1, r 6), .STORE (8, r 6, r 2, 8)⟩,
   ⟨40, .compressed 0xe816, .C_SDSP (2, r 5), .STORE (16, r 5, r 2, 8)⟩,
   ⟨42, .compressed 0xec02, .C_SDSP (3, r 0), .STORE (24, r 0, r 2, 8)⟩,
   ⟨44, .compressed 0xf01e, .C_SDSP (4, r 7), .STORE (32, r 7, r 2, 8)⟩,
   ⟨46, .compressed 0xf416, .C_SDSP (5, r 5), .STORE (40, r 5, r 2, 8)⟩,
   ⟨48, .compressed 0x862e, .C_MV (r 12, r 11), .RTYPE (r 11, r 0, r 12, .ADD)⟩,
   ⟨50, .base 0x01850593, .ITYPE (24, r 10, r 11, .ADDI), .ITYPE (24, r 10, r 11, .ADDI)⟩,
   ⟨54, .compressed 0x850a, .C_MV (r 10, r 2), .RTYPE (r 2, r 0, r 10, .ADD)⟩,
   ⟨56, .base 0xaa9fb0ef, .JAL (-17752, r 1), .JAL (-17752, r 1)⟩,
   ⟨60, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨62, .compressed 0x70c2, .C_LDSP (6, r 1), .LOAD (48, r 2, r 1, false, 8)⟩,
   ⟨64, .compressed 0x6121, .C_ADDI16SP 4, .ITYPE (64, r 2, r 2, .ADDI)⟩,
   ⟨66, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 70
def callee (base : BitVec 64) : BitVec 64 := base - 17696
def resume (base : BitVec 64) : BitVec 64 := base + 60

def siteAt (i : Fin 24) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : BitVec 64) (i : Fin 24) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt i).offset

def expand : instruction → Option ExecutionResult
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | i => StreamHandle.RISCV64.expand i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => QEvent.RISCV64.executeScalar scalar
  | _ => QEvent.RISCV64.executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

theorem call_target (base : BitVec 64) : sitePC base 19 + (-17752#64) = callee base := by
  change base + 56#64 + (-17752#64) = base - 17696#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

def sequential (base : Address) (i : Fin 24) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def prepare (base : Address) (i : Fin 24) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

def fetchedStep (base : BitVec 64) (i : Fin 24) (s t : Machine) : Prop :=
  let current := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s =
      .ok (QEvent.RISCV64.Encoding.fetchResult current.encoding) s ∧
    current.encoding.decode.run s = .ok current.instr s ∧
    (retireDecoded current.encoding.width current.instr).run s = .ok true t

end Libp2p.MsIs.RISCV64
