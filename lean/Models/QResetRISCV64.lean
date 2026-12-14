import Models.QEventRISCV64
import Models.MplexHeaderRISCV64

noncomputable section

namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Encoding Site Machine)
open MplexHeader.RISCV64 (jumpWord jumpImmediate jumpOffset)

class Placement where
  delta : BitVec 64
  fits : (jumpOffset (jumpImmediate (delta - 26#64))).signExtend 64 = delta - 26#64

variable [placement : Placement]

def callDelta : BitVec 64 := placement.delta - 26#64
def leaf (base : BitVec 64) : BitVec 64 := base + placement.delta
def immediate : BitVec 20 := jumpImmediate callDelta

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x7179, .C_ADDI16SP (-3), .ITYPE (-48, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xf406, .C_SDSP (5, r 1), .STORE (40, r 1, r 2, 8)⟩,
   ⟨4, .base 0x0005b283, .LOAD (0, r 11, r 5, false, 8), .LOAD (0, r 11, r 5, false, 8)⟩,
   ⟨8, .compressed 0xec2a, .C_SDSP (3, r 10), .STORE (24, r 10, r 2, 8)⟩,
   ⟨10, .compressed 0xf016, .C_SDSP (4, r 5), .STORE (32, r 5, r 2, 8)⟩,
   ⟨12, .compressed 0x4299, .C_LI (6, r 5), .ITYPE (6, r 0, r 5, .ADDI)⟩,
   ⟨14, .compressed 0xe016, .C_SDSP (0, r 5), .STORE (0, r 5, r 2, 8)⟩,
   ⟨16, .base 0x02000293, .ITYPE (32, r 0, r 5, .ADDI), .ITYPE (32, r 0, r 5, .ADDI)⟩,
   ⟨20, .compressed 0xe416, .C_SDSP (1, r 5), .STORE (8, r 5, r 2, 8)⟩,
   ⟨22, .compressed 0x858a, .C_MV (r 11, r 2), .RTYPE (r 2, r 0, r 11, .ADD)⟩,
   ⟨24, .compressed 0x0810, .C_ADDI4SPN (c 4, 4), .ITYPE (16, r 2, r 12, .ADDI)⟩,
   ⟨26, .base (jumpWord immediate), .JAL (jumpOffset immediate, r 1), .JAL (jumpOffset immediate, r 1)⟩,
   ⟨30, .compressed 0xe519, .C_BNEZ (7, c 2), .BTYPE (14, r 0, r 10, .BNE)⟩,
   ⟨32, .compressed 0x62e2, .C_LDSP (3, r 5), .LOAD (24, r 2, r 5, false, 8)⟩,
   ⟨34, .compressed 0x6342, .C_LDSP (2, r 6), .LOAD (16, r 2, r 6, false, 8)⟩,
   ⟨36, .compressed 0x929a, .C_ADD (r 5, r 6), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨38, .compressed 0x7302, .C_LDSP (4, r 6), .LOAD (32, r 2, r 6, false, 8)⟩,
   ⟨40, .base 0x0062b823, .STORE (16, r 6, r 5, 8), .STORE (16, r 6, r 5, 8)⟩,
   ⟨44, .compressed 0x70a2, .C_LDSP (5, r 1), .LOAD (40, r 2, r 1, false, 8)⟩,
   ⟨46, .compressed 0x6145, .C_ADDI16SP 3, .ITYPE (48, r 2, r 2, .ADDI)⟩,
   ⟨48, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 52

def siteAt (i : Fin 21) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : BitVec 64) (i : Fin 21) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 21) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def prepare (base : Address) (i : Fin 21) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

theorem call_target (base : BitVec 64) :
    sitePC base 11 + (jumpOffset immediate).signExtend 64 = leaf base := by
  change base + 26#64 + (jumpOffset immediate).signExtend 64 = base + placement.delta
  rw [show (jumpOffset immediate).signExtend 64 = callDelta from placement.fits, callDelta,
    BitVec.add_assoc, BitVec.add_comm 26#64, BitVec.sub_add_cancel]

def expand : instruction → Option ExecutionResult
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | i => MplexHeader.RISCV64.expand i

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

def fetchedStep (base : BitVec 64) (i : Fin 21) (s t : Machine) : Prop :=
  let sit := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s =
      .ok (QEvent.RISCV64.Encoding.fetchResult sit.encoding) s ∧
    sit.encoding.decode.run s = .ok sit.instr s ∧
    (retireDecoded sit.encoding.width sit.instr).run s = .ok true t

end Libp2p.QReset.RISCV64
