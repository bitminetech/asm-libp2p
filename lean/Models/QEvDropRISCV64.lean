import Models.HandleRISCV64
import Models.QEventRISCV64
import Reference.QEvDrop

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Encoding Site Machine)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def callee (base : Address) : Address := base - 59872

def resume (base : Address) : Address := base + 72

def sites : List Site :=
  [⟨0, .compressed 0x715d, .C_ADDI16SP (-5), .ITYPE (-80, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe486, .C_SDSP (9, r 1), .STORE (72, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0x618c, .C_LD (0, c 3, c 3), .LOAD (0, r 11, r 11, false, 8)⟩,
   ⟨6, .compressed 0x6918, .C_LD (2, c 2, c 6), .LOAD (16, r 10, r 14, false, 8)⟩,
   ⟨8, .base 0x01850793, .ITYPE (24, r 10, r 15, .ADDI), .ITYPE (24, r 10, r 15, .ADDI)⟩,
   ⟨12, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨14, .compressed 0xc991, .C_BEQZ (10, c 3), .BTYPE (20, r 0, r 11, .BEQ)⟩,
   ⟨16, .base 0x00e6f963, .BTYPE (18, r 14, r 13, .BGEU), .BTYPE (18, r 14, r 13, .BGEU)⟩,
   ⟨20, .base 0x00d782b3, .RTYPE (r 13, r 15, r 5, .ADD), .RTYPE (r 13, r 15, r 5, .ADD)⟩,
   ⟨24, .base 0x0002b283, .LOAD (0, r 5, r 5, false, 8), .LOAD (0, r 5, r 5, false, 8)⟩,
   ⟨28, .compressed 0x9696, .C_ADD (r 13, r 5), .RTYPE (r 5, r 13, r 13, .ADD)⟩,
   ⟨30, .compressed 0x15fd, .C_ADDI (-1, r 11), .ITYPE (-1, r 11, r 11, .ADDI)⟩,
   ⟨32, .compressed 0xb7fd, .C_J (-9), .JAL (-18, r 0)⟩,
   ⟨34, .compressed 0x8f15, .C_SUB (c 6, c 5), .RTYPE (r 13, r 14, r 14, .SUB)⟩,
   ⟨36, .compressed 0xe918, .C_SD (2, c 2, c 6), .STORE (16, r 14, r 10, 8)⟩,
   ⟨38, .compressed 0x06e1, .C_ADDI (24, r 13), .ITYPE (24, r 13, r 13, .ADDI)⟩,
   ⟨40, .compressed 0x862a, .C_MV (r 12, r 10), .RTYPE (r 10, r 0, r 12, .ADD)⟩,
   ⟨42, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨44, .compressed 0xe016, .C_SDSP (0, r 5), .STORE (0, r 5, r 2, 8)⟩,
   ⟨46, .compressed 0xe402, .C_SDSP (1, r 0), .STORE (8, r 0, r 2, 8)⟩,
   ⟨48, .base 0x000402b7, .UTYPE (64, r 5, .LUI), .UTYPE (64, r 5, .LUI)⟩,
   ⟨52, .compressed 0x02e1, .C_ADDI (24, r 5), .ITYPE (24, r 5, r 5, .ADDI)⟩,
   ⟨54, .compressed 0xe816, .C_SDSP (2, r 5), .STORE (16, r 5, r 2, 8)⟩,
   ⟨56, .compressed 0xec36, .C_SDSP (3, r 13), .STORE (24, r 13, r 2, 8)⟩,
   ⟨58, .compressed 0x42e1, .C_LI (24, r 5), .ITYPE (24, r 0, r 5, .ADDI)⟩,
   ⟨60, .compressed 0xf016, .C_SDSP (4, r 5), .STORE (32, r 5, r 2, 8)⟩,
   ⟨62, .compressed 0xf43a, .C_SDSP (5, r 14), .STORE (40, r 14, r 2, 8)⟩,
   ⟨64, .compressed 0x850a, .C_MV (r 10, r 2), .RTYPE (r 2, r 0, r 10, .ADD)⟩,
   ⟨66, .compressed 0x180c, .C_ADDI4SPN (c 3, 12), .ITYPE (48, r 2, r 11, .ADDI)⟩,
   ⟨68, .base 0xddcf10ef, .JAL (-59940, r 1), .JAL (-59940, r 1)⟩,
   ⟨72, .compressed 0x60a6, .C_LDSP (9, r 1), .LOAD (72, r 2, r 1, false, 8)⟩,
   ⟨74, .compressed 0x6161, .C_ADDI16SP 5, .ITYPE (80, r 2, r 2, .ADDI)⟩,
   ⟨76, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < image.length, mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 80

def siteAt (i : Fin 33) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : Address) (i : Fin 33) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 33) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

theorem call_target (base : Address) : sitePC base 29 + (-59940#64) = callee base := by
  change base + 68#64 + (-59940#64) = base - 59872#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_SUB (dst, src) => some (execute_C_SUB dst src)
  | .C_SD (imm, base, src) => some (execute_C_SD imm base src)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | .C_JR src => some (execute_C_JR src)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | .C_LD (imm, base, dst) => some (execute_C_LD imm base dst)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_J imm => some (execute_C_J imm)
  | _ => none

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) =>
    match scalar with
    | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
    | _ => QEvent.RISCV64.executeScalar scalar
  | _ => match i with
    | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
    | _ => QEvent.RISCV64.executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def prepare (base : Address) (i : Fin 33) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

def fetchedStep (base : Address) (i : Fin 33) (s t : Machine) : Prop :=
  let row := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s = .ok (Handle.RISCV64.Encoding.fetchResult row.encoding) s ∧
    row.encoding.decode.run s = .ok row.instr s ∧
    (retireDecoded row.encoding.width row.instr).run s = .ok true t

end Libp2p.QEvDrop.RISCV64
