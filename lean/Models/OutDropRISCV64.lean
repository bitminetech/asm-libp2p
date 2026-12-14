import Models.QEventRISCV64
import Models.StreamHandleRISCV64
import Reference.OutDrop

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Encoding Site Machine)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def callee (base : Address) : Address := base - 34976

def resume (base : Address) : Address := base + 58

def sites : List Site :=
  [⟨0, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨4, .base 0x0005b303, .LOAD (0, r 11, r 6, false, 8), .LOAD (0, r 11, r 6, false, 8)⟩,
   ⟨8, .base 0x30000393, .ITYPE (768, r 0, r 7, .ADDI), .ITYPE (768, r 0, r 7, .ADDI)⟩,
   ⟨12, .base 0x0263ef63, .BTYPE (62, r 6, r 7, .BLTU), .BTYPE (62, r 6, r 7, .BLTU)⟩,
   ⟨16, .base 0x02536d63, .BTYPE (58, r 5, r 6, .BLTU), .BTYPE (58, r 5, r 6, .BLTU)⟩,
   ⟨20, .compressed 0x715d, .C_ADDI16SP (-5), .ITYPE (-80, r 2, r 2, .ADDI)⟩,
   ⟨22, .base 0x40530333, .RTYPE (r 5, r 6, r 6, .SUB), .RTYPE (r 5, r 6, r 6, .SUB)⟩,
   ⟨26, .compressed 0xfc2e, .C_SDSP (7, r 11), .STORE (56, r 11, r 2, 8)⟩,
   ⟨28, .compressed 0xe09a, .C_SDSP (8, r 6), .STORE (64, r 6, r 2, 8)⟩,
   ⟨30, .compressed 0xe486, .C_SDSP (9, r 1), .STORE (72, r 1, r 2, 8)⟩,
   ⟨32, .compressed 0x4e05, .C_LI (1, r 28), .ITYPE (1, r 0, r 28, .ADDI)⟩,
   ⟨34, .compressed 0xe072, .C_SDSP (0, r 28), .STORE (0, r 28, r 2, 8)⟩,
   ⟨36, .compressed 0xe402, .C_SDSP (1, r 0), .STORE (8, r 0, r 2, 8)⟩,
   ⟨38, .compressed 0xe81e, .C_SDSP (2, r 7), .STORE (16, r 7, r 2, 8)⟩,
   ⟨40, .compressed 0xec16, .C_SDSP (3, r 5), .STORE (24, r 5, r 2, 8)⟩,
   ⟨42, .compressed 0xf002, .C_SDSP (4, r 0), .STORE (32, r 0, r 2, 8)⟩,
   ⟨44, .compressed 0xf41a, .C_SDSP (5, r 6), .STORE (40, r 6, r 2, 8)⟩,
   ⟨46, .base 0x00858613, .ITYPE (8, r 11, r 12, .ADDI), .ITYPE (8, r 11, r 12, .ADDI)⟩,
   ⟨50, .compressed 0x180c, .C_ADDI4SPN (c 3, 12), .ITYPE (48, r 2, r 11, .ADDI)⟩,
   ⟨52, .compressed 0x850a, .C_MV (r 10, r 2), .RTYPE (r 2, r 0, r 10, .ADD)⟩,
   ⟨54, .base 0xf2af70ef, .JAL (-35030, r 1), .JAL (-35030, r 1)⟩,
   ⟨58, .compressed 0xe509, .C_BNEZ (5, c 2), .BTYPE (10, r 0, r 10, .BNE)⟩,
   ⟨60, .compressed 0x72e2, .C_LDSP (7, r 5), .LOAD (56, r 2, r 5, false, 8)⟩,
   ⟨62, .compressed 0x6306, .C_LDSP (8, r 6), .LOAD (64, r 2, r 6, false, 8)⟩,
   ⟨64, .base 0x0062b023, .STORE (0, r 6, r 5, 8), .STORE (0, r 6, r 5, 8)⟩,
   ⟨68, .compressed 0x60a6, .C_LDSP (9, r 1), .LOAD (72, r 2, r 1, false, 8)⟩,
   ⟨70, .compressed 0x6161, .C_ADDI16SP 5, .ITYPE (80, r 2, r 2, .ADDI)⟩,
   ⟨72, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨74, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨76, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < image.length, mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 80

def siteAt (i : Fin 30) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : Address) (i : Fin 30) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 30) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

theorem call_target (base : Address) : sitePC base 20 + (-35030#64) = callee base := by
  change base + 54#64 + (-35030#64) = base - 34976#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | _ => StreamHandle.RISCV64.expand i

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

def prepare (base : Address) (i : Fin 30) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

def fetchedStep (base : Address) (i : Fin 30) (s t : Machine) : Prop :=
  let row := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s = .ok (Handle.RISCV64.Encoding.fetchResult row.encoding) s ∧
    row.encoding.decode.run s = .ok row.instr s ∧
    (retireDecoded row.encoding.width row.instr).run s = .ok true t

end Libp2p.OutDrop.RISCV64
