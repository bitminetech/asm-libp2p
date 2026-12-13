import Models.QEventRISCV64
import Models.StreamHandleRISCV64
import Reference.SendsPartial

noncomputable section

namespace Libp2p.SendsPartial.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Encoding Site Machine)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def flagsEntry (base : Address) : Address := base - 176
def topicEntry (base : Address) : Address := base - 16384
def flagsResume (base : Address) : Address := base + 16
def topicResume (base : Address) : Address := base + 28

def sites : List Site :=
  [⟨0, .compressed 0x7179, .C_ADDI16SP (-3), .ITYPE (-48, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xe42a, .C_SDSP (1, r 10), .STORE (8, r 10, r 2, 8)⟩,
   ⟨6, .compressed 0xe82e, .C_SDSP (2, r 11), .STORE (16, r 11, r 2, 8)⟩,
   ⟨8, .compressed 0xec32, .C_SDSP (3, r 12), .STORE (24, r 12, r 2, 8)⟩,
   ⟨10, .compressed 0x1010, .C_ADDI4SPN (c 4, 8), .ITYPE (32, r 2, r 12, .ADDI)⟩,
   ⟨12, .base 0xf45ff0ef, .JAL (-188, r 1), .JAL (-188, r 1)⟩,
   ⟨16, .compressed 0x6522, .C_LDSP (1, r 10), .LOAD (8, r 2, r 10, false, 8)⟩,
   ⟨18, .compressed 0x65c2, .C_LDSP (2, r 11), .LOAD (16, r 2, r 11, false, 8)⟩,
   ⟨20, .compressed 0x05a1, .C_ADDI (8, r 11), .ITYPE (8, r 11, r 11, .ADDI)⟩,
   ⟨22, .compressed 0x1030, .C_ADDI4SPN (c 4, 10), .ITYPE (40, r 2, r 12, .ADDI)⟩,
   ⟨24, .base 0xfe9fb0ef, .JAL (-16408, r 1), .JAL (-16408, r 1)⟩,
   ⟨28, .compressed 0x62a2, .C_LDSP (1, r 5), .LOAD (8, r 2, r 5, false, 8)⟩,
   ⟨30, .compressed 0x7322, .C_LDSP (5, r 6), .LOAD (40, r 2, r 6, false, 8)⟩,
   ⟨32, .compressed 0x929a, .C_ADD (r 5, r 6), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨34, .base 0x0082b283, .LOAD (8, r 5, r 5, false, 8), .LOAD (8, r 5, r 5, false, 8)⟩,
   ⟨38, .base 0x0022d293, .SHIFTIOP (2, r 5, r 5, .SRLI), .SHIFTIOP (2, r 5, r 5, .SRLI)⟩,
   ⟨42, .compressed 0x7302, .C_LDSP (4, r 6), .LOAD (32, r 2, r 6, false, 8)⟩,
   ⟨44, .base 0x00135313, .SHIFTIOP (1, r 6, r 6, .SRLI), .SHIFTIOP (1, r 6, r 6, .SRLI)⟩,
   ⟨48, .base 0x0062f2b3, .RTYPE (r 6, r 5, r 5, .AND), .RTYPE (r 6, r 5, r 5, .AND)⟩,
   ⟨52, .base 0x0012f293, .ITYPE (1, r 5, r 5, .ANDI), .ITYPE (1, r 5, r 5, .ANDI)⟩,
   ⟨56, .compressed 0x6662, .C_LDSP (3, r 12), .LOAD (24, r 2, r 12, false, 8)⟩,
   ⟨58, .base 0x00563023, .STORE (0, r 5, r 12, 8), .STORE (0, r 5, r 12, 8)⟩,
   ⟨62, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨64, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨66, .compressed 0x6145, .C_ADDI16SP 3, .ITYPE (48, r 2, r 2, .ADDI)⟩,
   ⟨68, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < image.length, mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 72

def siteAt (i : Fin 27) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : Address) (i : Fin 27) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 27) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

theorem flags_target (base : Address) : sitePC base 6 + (-188#64) = flagsEntry base := by
  change base + 12#64 + (-188#64) = base - 176#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem topic_target (base : Address) : sitePC base 11 + (-16408#64) = topicEntry base := by
  change base + 24#64 + (-16408#64) = base - 16384#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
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

def prepare (base : Address) (i : Fin 27) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

def fetchedStep (base : Address) (i : Fin 27) (s t : Machine) : Prop :=
  let row := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s = .ok (Handle.RISCV64.Encoding.fetchResult row.encoding) s ∧
    row.encoding.decode.run s = .ok row.instr s ∧
    (retireDecoded row.encoding.width row.instr).run s = .ok true t

end Libp2p.SendsPartial.RISCV64
