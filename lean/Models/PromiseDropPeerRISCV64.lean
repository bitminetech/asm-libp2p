import Models.QEventRISCV64
import Models.StreamHandleRISCV64
import Reference.PromiseDropPeer

noncomputable section

namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Encoding Site Machine)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x619c, .C_LD (0, c 3, c 7), .LOAD (0, r 11, r 15, false, 8)⟩,
   ⟨2, .base 0x5a053583, .LOAD (1440, r 10, r 11, false, 8), .LOAD (1440, r 10, r 11, false, 8)⟩,
   ⟨6, .compressed 0x95aa, .C_ADD (r 11, r 10), .RTYPE (r 10, r 11, r 11, .ADD)⟩,
   ⟨8, .base 0x40000513, .ITYPE (1024, r 0, r 10, .ADDI), .ITYPE (1024, r 0, r 10, .ADDI)⟩,
   ⟨12, .compressed 0x56fd, .C_LI (-1, r 13), .ITYPE (-1, r 0, r 13, .ADDI)⟩,
   ⟨14, .compressed 0x6198, .C_LD (0, c 3, c 6), .LOAD (0, r 11, r 14, false, 8)⟩,
   ⟨16, .base 0x00f71363, .BTYPE (6, r 15, r 14, .BNE), .BTYPE (6, r 15, r 14, .BNE)⟩,
   ⟨20, .compressed 0xe194, .C_SD (0, c 3, c 5), .STORE (0, r 13, r 11, 8)⟩,
   ⟨22, .base 0x03858593, .ITYPE (56, r 11, r 11, .ADDI), .ITYPE (56, r 11, r 11, .ADDI)⟩,
   ⟨26, .compressed 0x157d, .C_ADDI (-1, r 10), .ITYPE (-1, r 10, r 10, .ADDI)⟩,
   ⟨28, .compressed 0xf96d, .C_BNEZ (-7, c 2), .BTYPE (-14, r 0, r 10, .BNE)⟩,
   ⟨30, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < image.length, mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 34

def siteAt (i : Fin 12) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : Address) (i : Fin 12) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 12) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_SD (imm, base, src) => some (execute_C_SD imm base src)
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

def prepare (base : Address) (i : Fin 12) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

def fetchedStep (base : Address) (i : Fin 12) (s t : Machine) : Prop :=
  let row := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s = .ok (Handle.RISCV64.Encoding.fetchResult row.encoding) s ∧
    row.encoding.decode.run s = .ok row.instr s ∧
    (retireDecoded row.encoding.width row.instr).run s = .ok true t

end Libp2p.PromiseDropPeer.RISCV64
