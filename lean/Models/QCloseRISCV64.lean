import Models.QEventRISCV64
import Models.StreamHandleRISCV64
import Reference.QClose

noncomputable section

namespace Libp2p.QClose.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Encoding Site Machine)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def callee (base : Address) : Address := base - 64

def resume (base : Address) : Address := base + 30

def sites : List Site :=
  [⟨0, .compressed 0x7179, .C_ADDI16SP (-3), .ITYPE (-48, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨4, .base 0x0005b283, .LOAD (0, r 11, r 5, false, 8), .LOAD (0, r 11, r 5, false, 8)⟩,
   ⟨8, .compressed 0xf02a, .C_SDSP (4, r 10), .STORE (32, r 10, r 2, 8)⟩,
   ⟨10, .compressed 0xf416, .C_SDSP (5, r 5), .STORE (40, r 5, r 2, 8)⟩,
   ⟨12, .compressed 0x429d, .C_LI (7, r 5), .ITYPE (7, r 0, r 5, .ADDI)⟩,
   ⟨14, .base 0x02000313, .ITYPE (32, r 0, r 6, .ADDI), .ITYPE (32, r 0, r 6, .ADDI)⟩,
   ⟨18, .compressed 0xe416, .C_SDSP (1, r 5), .STORE (8, r 5, r 2, 8)⟩,
   ⟨20, .compressed 0xe81a, .C_SDSP (2, r 6), .STORE (16, r 6, r 2, 8)⟩,
   ⟨22, .compressed 0x002c, .C_ADDI4SPN (c 3, 2), .ITYPE (8, r 2, r 11, .ADDI)⟩,
   ⟨24, .compressed 0x0830, .C_ADDI4SPN (c 4, 6), .ITYPE (24, r 2, r 12, .ADDI)⟩,
   ⟨26, .base 0xfa7ff0ef, .JAL (-90, r 1), .JAL (-90, r 1)⟩,
   ⟨30, .compressed 0xe519, .C_BNEZ (7, c 2), .BTYPE (14, r 0, r 10, .BNE)⟩,
   ⟨32, .compressed 0x62e2, .C_LDSP (3, r 5), .LOAD (24, r 2, r 5, false, 8)⟩,
   ⟨34, .compressed 0x7302, .C_LDSP (4, r 6), .LOAD (32, r 2, r 6, false, 8)⟩,
   ⟨36, .compressed 0x73a2, .C_LDSP (5, r 7), .LOAD (40, r 2, r 7, false, 8)⟩,
   ⟨38, .compressed 0x9316, .C_ADD (r 6, r 5), .RTYPE (r 5, r 6, r 6, .ADD)⟩,
   ⟨40, .base 0x00733823, .STORE (16, r 7, r 6, 8), .STORE (16, r 7, r 6, 8)⟩,
   ⟨44, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨46, .compressed 0x6145, .C_ADDI16SP 3, .ITYPE (48, r 2, r 2, .ADDI)⟩,
   ⟨48, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < image.length, mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 52

def siteAt (i : Fin 21) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : Address) (i : Fin 21) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 21) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

theorem call_target (base : Address) : sitePC base 11 + (-90#64) = callee base := by
  change base + 26#64 + (-90#64) = base - 64#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

def expand (i : instruction) : Option ExecutionResult :=
  match i with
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

def prepare (base : Address) (i : Fin 21) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

def fetchedStep (base : Address) (i : Fin 21) (s t : Machine) : Prop :=
  let row := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s = .ok (Handle.RISCV64.Encoding.fetchResult row.encoding) s ∧
    row.encoding.decode.run s = .ok row.instr s ∧
    (retireDecoded row.encoding.width row.instr).run s = .ok true t

end Libp2p.QClose.RISCV64
