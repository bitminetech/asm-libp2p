import Models.HandleRISCV64
import Models.MplexHeaderRISCV64

noncomputable section

namespace Libp2p.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Encoding Site Machine)
open MplexHeader.RISCV64 (jumpWord jumpImmediate jumpOffset)

class Placement where
  delta : BitVec 64
  fits : (jumpOffset (jumpImmediate (delta - 34#64))).signExtend 64 = delta - 34#64

variable [placement : Placement]

def callDelta : BitVec 64 := placement.delta - 34#64
def leaf (base : BitVec 64) : BitVec 64 := base + placement.delta
def immediate : BitVec 20 := jumpImmediate callDelta

private abbrev r : BitVec 5 → regidx := .Regidx

def sites : List Site :=
  [⟨0, .compressed 0x1101, .C_ADDI (-32, r 2), .ITYPE (-32, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xec06, .C_SDSP (3, r 1), .STORE (24, r 1, r 2, 8)⟩,
   ⟨4, .base 0x0005b283, .LOAD (0, r 11, r 5, false, 8), .LOAD (0, r 11, r 5, false, 8)⟩,
   ⟨8, .compressed 0xe016, .C_SDSP (0, r 5), .STORE (0, r 5, r 2, 8)⟩,
   ⟨10, .base 0x52053283, .LOAD (1312, r 10, r 5, false, 8), .LOAD (1312, r 10, r 5, false, 8)⟩,
   ⟨14, .compressed 0xe416, .C_SDSP (1, r 5), .STORE (8, r 5, r 2, 8)⟩,
   ⟨16, .base 0x001d32b7, .UTYPE (0x1d3, r 5, .LUI), .UTYPE (0x1d3, r 5, .LUI)⟩,
   ⟨20, .base 0x7a728293, .ITYPE (1959, r 5, r 5, .ADDI), .ITYPE (1959, r 5, r 5, .ADDI)⟩,
   ⟨24, .compressed 0x02b2, .C_SLLI (12, r 5), .SHIFTIOP (12, r 5, r 5, .SLLI)⟩,
   ⟨26, .base 0xf4e28293, .ITYPE (-178, r 5, r 5, .ADDI), .ITYPE (-178, r 5, r 5, .ADDI)⟩,
   ⟨30, .compressed 0xe816, .C_SDSP (2, r 5), .STORE (16, r 5, r 2, 8)⟩,
   ⟨32, .compressed 0x858a, .C_MV (r 11, r 2), .RTYPE (r 2, r 0, r 11, .ADD)⟩,
   ⟨34, .base (jumpWord immediate), .JAL (jumpOffset immediate, r 1), .JAL (jumpOffset immediate, r 1)⟩,
   ⟨38, .compressed 0x60e2, .C_LDSP (3, r 1), .LOAD (24, r 2, r 1, false, 8)⟩,
   ⟨40, .compressed 0x6105, .C_ADDI16SP (2), .ITYPE (32, r 2, r 2, .ADDI)⟩,
   ⟨42, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 46

def siteAt (i : Fin 16) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : BitVec 64) (i : Fin 16) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 16) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def prepare (base : Address) (i : Fin 16) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

theorem call_target (base : BitVec 64) :
    sitePC base 12 + (jumpOffset immediate).signExtend 64 = leaf base := by
  change base + 34#64 + (jumpOffset immediate).signExtend 64 = base + placement.delta
  rw [show (jumpOffset immediate).signExtend 64 = callDelta from placement.fits, callDelta,
    BitVec.add_assoc, BitVec.add_comm 34#64, BitVec.sub_add_cancel]

def expand : instruction → Option ExecutionResult
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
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

def fetchedStep (base : BitVec 64) (i : Fin 16) (s t : Machine) : Prop :=
  let sit := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s =
      .ok (Handle.RISCV64.Encoding.fetchResult sit.encoding) s ∧
    sit.encoding.decode.run s = .ok sit.instr s ∧
    (retireDecoded sit.encoding.width sit.instr).run s = .ok true t

end Libp2p.StreamHandle.RISCV64
