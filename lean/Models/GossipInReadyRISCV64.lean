import Models.QEventRISCV64
import Models.StreamHandleRISCV64
import Reference.GossipInReady

noncomputable section

namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Encoding Site Machine)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def streamEntry (base : Address) : Address := base - 19104
def peerEntry (base : Address) : Address := base - 7616
def streamResume (base : Address) : Address := base + 14
def peerResume (base : Address) : Address := base + 38

def sites : List Site :=
  [⟨0, .compressed 0x7179, .C_ADDI16SP (-3), .ITYPE (-48, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xe42a, .C_SDSP (1, r 10), .STORE (8, r 10, r 2, 8)⟩,
   ⟨6, .compressed 0xe82e, .C_SDSP (2, r 11), .STORE (16, r 11, r 2, 8)⟩,
   ⟨8, .compressed 0x0830, .C_ADDI4SPN (c 4, 6), .ITYPE (24, r 2, r 12, .ADDI)⟩,
   ⟨10, .base 0xd56fb0ef, .JAL (-19114, r 1), .JAL (-19114, r 1)⟩,
   ⟨14, .compressed 0x6522, .C_LDSP (1, r 10), .LOAD (8, r 2, r 10, false, 8)⟩,
   ⟨16, .compressed 0x65c2, .C_LDSP (2, r 11), .LOAD (16, r 2, r 11, false, 8)⟩,
   ⟨18, .base 0x0005b283, .LOAD (0, r 11, r 5, false, 8), .LOAD (0, r 11, r 5, false, 8)⟩,
   ⟨22, .compressed 0x92aa, .C_ADD (r 5, r 10), .RTYPE (r 10, r 5, r 5, .ADD)⟩,
   ⟨24, .base 0x0382b283, .LOAD (56, r 5, r 5, false, 8), .LOAD (56, r 5, r 5, false, 8)⟩,
   ⟨28, .compressed 0xf016, .C_SDSP (4, r 5), .STORE (32, r 5, r 2, 8)⟩,
   ⟨30, .compressed 0x100c, .C_ADDI4SPN (c 3, 8), .ITYPE (32, r 2, r 11, .ADDI)⟩,
   ⟨32, .compressed 0x1030, .C_ADDI4SPN (c 4, 10), .ITYPE (40, r 2, r 12, .ADDI)⟩,
   ⟨34, .base 0xa1efe0ef, .JAL (-7650, r 1), .JAL (-7650, r 1)⟩,
   ⟨38, .compressed 0x72a2, .C_LDSP (5, r 5), .LOAD (40, r 2, r 5, false, 8)⟩,
   ⟨40, .compressed 0x6322, .C_LDSP (1, r 6), .LOAD (8, r 2, r 6, false, 8)⟩,
   ⟨42, .compressed 0x929a, .C_ADD (r 5, r 6), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨44, .compressed 0x6362, .C_LDSP (3, r 6), .LOAD (24, r 2, r 6, false, 8)⟩,
   ⟨46, .base 0x0462bc23, .STORE (88, r 6, r 5, 8), .STORE (88, r 6, r 5, 8)⟩,
   ⟨50, .base 0x0482b303, .LOAD (72, r 5, r 6, false, 8), .LOAD (72, r 5, r 6, false, 8)⟩,
   ⟨54, .base 0xf8f37313, .ITYPE (-113, r 6, r 6, .ANDI), .ITYPE (-113, r 6, r 6, .ANDI)⟩,
   ⟨58, .base 0x0462b423, .STORE (72, r 6, r 5, 8), .STORE (72, r 6, r 5, 8)⟩,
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

theorem stream_target (base : Address) : sitePC base 5 + (-19114#64) = streamEntry base := by
  change base + 10#64 + (-19114#64) = base - 19104#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem peer_target (base : Address) : sitePC base 14 + (-7650#64) = peerEntry base := by
  change base + 34#64 + (-7650#64) = base - 7616#64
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

end Libp2p.GossipInReady.RISCV64
