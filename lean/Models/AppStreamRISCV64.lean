import Models.StreamRISCV64
import Models.MplexHeaderRISCV64

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Encoding Site Machine)
open MplexHeader.RISCV64 (jumpWord jumpImmediate jumpOffset)

class Placement where
  delta : BitVec 64
  fits : (jumpOffset (jumpImmediate (delta - 10#64))).signExtend 64 = delta - 10#64

variable [placement : Placement]

def callDelta : BitVec 64 := placement.delta - 10#64
def leaf (base : BitVec 64) : BitVec 64 := base + placement.delta
def immediate : BitVec 20 := jumpImmediate callDelta

private abbrev r : BitVec 5 → regidx := .Regidx

private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x1101, .C_ADDI (-32, r 2), .ITYPE (-32, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xec06, .C_SDSP (3, r 1), .STORE (24, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xe02a, .C_SDSP (0, r 10), .STORE (0, r 10, r 2, 8)⟩,
   ⟨6, .compressed 0xe432, .C_SDSP (1, r 12), .STORE (8, r 12, r 2, 8)⟩,
   ⟨8, .compressed 0x0810, .C_ADDI4SPN (c 4, 4), .ITYPE (16, r 2, r 12, .ADDI)⟩,
   ⟨10, .base (jumpWord immediate), .JAL (jumpOffset immediate, r 1), .JAL (jumpOffset immediate, r 1)⟩,
   ⟨14, .compressed 0x6282, .C_LDSP (0, r 5), .LOAD (0, r 2, r 5, false, 8)⟩,
   ⟨16, .compressed 0x6322, .C_LDSP (1, r 6), .LOAD (8, r 2, r 6, false, 8)⟩,
   ⟨18, .compressed 0x63c2, .C_LDSP (2, r 7), .LOAD (16, r 2, r 7, false, 8)⟩,
   ⟨20, .base 0x00038f63, .BTYPE (30, r 0, r 7, .BEQ), .BTYPE (30, r 0, r 7, .BEQ)⟩,
   ⟨24, .compressed 0x929e, .C_ADD (r 5, r 7), .RTYPE (r 7, r 5, r 5, .ADD)⟩,
   ⟨26, .base 0x0202be03, .LOAD (32, r 5, r 28, false, 8), .LOAD (32, r 5, r 28, false, 8)⟩,
   ⟨30, .compressed 0x4e8d, .C_LI (3, r 29), .ITYPE (3, r 0, r 29, .ADDI)⟩,
   ⟨32, .base 0x01de1863, .BTYPE (16, r 29, r 28, .BNE), .BTYPE (16, r 29, r 28, .BNE)⟩,
   ⟨36, .base 0x0182be03, .LOAD (24, r 5, r 28, false, 8), .LOAD (24, r 5, r 28, false, 8)⟩,
   ⟨40, .base 0x080e7e13, .ITYPE (128, r 28, r 28, .ANDI), .ITYPE (128, r 28, r 28, .ANDI)⟩,
   ⟨44, .base 0x000e1363, .BTYPE (6, r 0, r 28, .BNE), .BTYPE (6, r 0, r 28, .BNE)⟩,
   ⟨48, .compressed 0x4381, .C_LI (0, r 7), .ITYPE (0, r 0, r 7, .ADDI)⟩,
   ⟨50, .base 0x00733023, .STORE (0, r 7, r 6, 8), .STORE (0, r 7, r 6, 8)⟩,
   ⟨54, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨56, .compressed 0x60e2, .C_LDSP (3, r 1), .LOAD (24, r 2, r 1, false, 8)⟩,
   ⟨58, .compressed 0x6105, .C_ADDI16SP 2, .ITYPE (32, r 2, r 2, .ADDI)⟩,
   ⟨60, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 64

def siteAt (i : Fin 23) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : BitVec 64) (i : Fin 23) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 23) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def prepare (base : Address) (i : Fin 23) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

theorem call_target (base : BitVec 64) :
    sitePC base 5 + (jumpOffset immediate).signExtend 64 = leaf base := by
  change base + 10#64 + (jumpOffset immediate).signExtend 64 = base + placement.delta
  rw [show (jumpOffset immediate).signExtend 64 = callDelta from placement.fits, callDelta,
    BitVec.add_assoc, BitVec.add_comm 10#64, BitVec.sub_add_cancel]

def expand : instruction → Option ExecutionResult
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | i => MplexHeader.RISCV64.expand i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => Handle.RISCV64.executeScalar scalar
  | _ => Handle.RISCV64.executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def fetchedStep (base : BitVec 64) (i : Fin 23) (s t : Machine) : Prop :=
  let sit := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s =
      .ok (Handle.RISCV64.Encoding.fetchResult sit.encoding) s ∧
    sit.encoding.decode.run s = .ok sit.instr s ∧
    (retireDecoded sit.encoding.width sit.instr).run s = .ok true t

end Libp2p.AppStream.RISCV64
