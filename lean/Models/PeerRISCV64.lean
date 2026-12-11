import Models.HandleRISCV64
import Models.MplexHeaderRISCV64

noncomputable section

namespace Libp2p.Peer.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Encoding Site Machine)
open MplexHeader.RISCV64 (jumpWord jumpImmediate jumpOffset)

class Placement where
  delta : BitVec 64
  fits : (jumpOffset (jumpImmediate (delta - 32#64))).signExtend 64 = delta - 32#64

variable [placement : Placement]

def callDelta : BitVec 64 := placement.delta - 32#64
def leaf (base : BitVec 64) : BitVec 64 := base + placement.delta
def immediate : BitVec 20 := jumpImmediate callDelta

private abbrev r : BitVec 5 → regidx := .Regidx

private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x7139, .C_ADDI16SP (-4), .ITYPE (-64, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xfc06, .C_SDSP (7, r 1), .STORE (56, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xec2a, .C_SDSP (3, r 10), .STORE (24, r 10, r 2, 8)⟩,
   ⟨6, .compressed 0xf032, .C_SDSP (4, r 12), .STORE (32, r 12, r 2, 8)⟩,
   ⟨8, .compressed 0x862e, .C_MV (r 12, r 11), .RTYPE (r 11, r 0, r 12, .ADD)⟩,
   ⟨10, .base 0x53053283, .LOAD (1328, r 10, r 5, false, 8), .LOAD (1328, r 10, r 5, false, 8)⟩,
   ⟨14, .compressed 0xe016, .C_SDSP (0, r 5), .STORE (0, r 5, r 2, 8)⟩,
   ⟨16, .base 0x53853283, .LOAD (1336, r 10, r 5, false, 8), .LOAD (1336, r 10, r 5, false, 8)⟩,
   ⟨20, .compressed 0xe416, .C_SDSP (1, r 5), .STORE (8, r 5, r 2, 8)⟩,
   ⟨22, .base 0x0b800293, .ITYPE (184, r 0, r 5, .ADDI), .ITYPE (184, r 0, r 5, .ADDI)⟩,
   ⟨26, .compressed 0xe816, .C_SDSP (2, r 5), .STORE (16, r 5, r 2, 8)⟩,
   ⟨28, .compressed 0x858a, .C_MV (r 11, r 2), .RTYPE (r 2, r 0, r 11, .ADD)⟩,
   ⟨30, .compressed 0x1034, .C_ADDI4SPN (c 5, 10), .ITYPE (40, r 2, r 13, .ADDI)⟩,
   ⟨32, .base (jumpWord immediate), .JAL (jumpOffset immediate, r 1), .JAL (jumpOffset immediate, r 1)⟩,
   ⟨36, .compressed 0x7522, .C_LDSP (5, r 10), .LOAD (40, r 2, r 10, false, 8)⟩,
   ⟨38, .compressed 0xc909, .C_BEQZ (9, c 2), .BTYPE (18, r 0, r 10, .BEQ)⟩,
   ⟨40, .compressed 0x62e2, .C_LDSP (3, r 5), .LOAD (24, r 2, r 5, false, 8)⟩,
   ⟨42, .compressed 0x92aa, .C_ADD (r 5, r 10), .RTYPE (r 10, r 5, r 5, .ADD)⟩,
   ⟨44, .base 0x0042a283, .LOAD (4, r 5, r 5, false, 4), .LOAD (4, r 5, r 5, false, 4)⟩,
   ⟨48, .compressed 0x4305, .C_LI (1, r 6), .ITYPE (1, r 0, r 6, .ADDI)⟩,
   ⟨50, .base 0x00628363, .BTYPE (6, r 6, r 5, .BEQ), .BTYPE (6, r 6, r 5, .BEQ)⟩,
   ⟨54, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨56, .compressed 0x7282, .C_LDSP (4, r 5), .LOAD (32, r 2, r 5, false, 8)⟩,
   ⟨58, .base 0x00a2b023, .STORE (0, r 10, r 5, 8), .STORE (0, r 10, r 5, 8)⟩,
   ⟨62, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨64, .compressed 0x70e2, .C_LDSP (7, r 1), .LOAD (56, r 2, r 1, false, 8)⟩,
   ⟨66, .compressed 0x6121, .C_ADDI16SP 4, .ITYPE (64, r 2, r 2, .ADDI)⟩,
   ⟨68, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 72

def siteAt (i : Fin 28) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : BitVec 64) (i : Fin 28) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 28) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def prepare (base : Address) (i : Fin 28) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

theorem call_target (base : BitVec 64) :
    sitePC base 13 + (jumpOffset immediate).signExtend 64 = leaf base := by
  change base + 32#64 + (jumpOffset immediate).signExtend 64 = base + placement.delta
  rw [show (jumpOffset immediate).signExtend 64 = callDelta from placement.fits, callDelta,
    BitVec.add_assoc, BitVec.add_comm 32#64, BitVec.sub_add_cancel]

def expand : instruction → Option ExecutionResult
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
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

def fetchedStep (base : BitVec 64) (i : Fin 28) (s t : Machine) : Prop :=
  let sit := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s =
      .ok (Handle.RISCV64.Encoding.fetchResult sit.encoding) s ∧
    sit.encoding.decode.run s = .ok sit.instr s ∧
    (retireDecoded sit.encoding.width sit.instr).run s = .ok true t

end Libp2p.Peer.RISCV64
