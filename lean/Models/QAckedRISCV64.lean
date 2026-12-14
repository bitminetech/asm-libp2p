import Models.HandleRISCV64
import Models.MplexHeaderRISCV64

noncomputable section

namespace Libp2p.QAcked.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Encoding Site Machine)
open MplexHeader.RISCV64 (jumpWord jumpImmediate jumpOffset)

class Placement where
  delta : BitVec 64
  fits : (jumpOffset (jumpImmediate (delta - 42#64))).signExtend 64 = delta - 42#64

variable [placement : Placement]

def callDelta : BitVec 64 := placement.delta - 42#64
def leaf (base : BitVec 64) : BitVec 64 := base + placement.delta
def immediate : BitVec 20 := jumpImmediate callDelta

private abbrev r : BitVec 5 → regidx := .Regidx

private abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x7119, .C_ADDI16SP (-8), .ITYPE ((-128), r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xe422, .C_SDSP (1, r 8), .STORE (8, r 8, r 2, 8)⟩,
   ⟨6, .compressed 0xe826, .C_SDSP (2, r 9), .STORE (16, r 9, r 2, 8)⟩,
   ⟨8, .compressed 0xec4a, .C_SDSP (3, r 18), .STORE (24, r 18, r 2, 8)⟩,
   ⟨10, .compressed 0xf04e, .C_SDSP (4, r 19), .STORE (32, r 19, r 2, 8)⟩,
   ⟨12, .compressed 0xf452, .C_SDSP (5, r 20), .STORE (40, r 20, r 2, 8)⟩,
   ⟨14, .compressed 0xf856, .C_SDSP (6, r 21), .STORE (48, r 21, r 2, 8)⟩,
   ⟨16, .compressed 0xfc5a, .C_SDSP (7, r 22), .STORE (56, r 22, r 2, 8)⟩,
   ⟨18, .compressed 0xe0de, .C_SDSP (8, r 23), .STORE (64, r 23, r 2, 8)⟩,
   ⟨20, .compressed 0xe4e2, .C_SDSP (9, r 24), .STORE (72, r 24, r 2, 8)⟩,
   ⟨22, .compressed 0xe8e6, .C_SDSP (10, r 25), .STORE (80, r 25, r 2, 8)⟩,
   ⟨24, .compressed 0xecea, .C_SDSP (11, r 26), .STORE (88, r 26, r 2, 8)⟩,
   ⟨26, .compressed 0xf0ee, .C_SDSP (12, r 27), .STORE (96, r 27, r 2, 8)⟩,
   ⟨28, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨30, .compressed 0x892e, .C_MV (r 18, r 11), .RTYPE (r 11, r 0, r 18, .ADD)⟩,
   ⟨32, .compressed 0x6088, .C_LD (0, c 1, c 2), .LOAD (0, r 9, r 10, false, 8)⟩,
   ⟨34, .compressed 0xf8aa, .C_SDSP (14, r 10), .STORE (112, r 10, r 2, 8)⟩,
   ⟨36, .compressed 0x854a, .C_MV (r 10, r 18), .RTYPE (r 18, r 0, r 10, .ADD)⟩,
   ⟨38, .compressed 0x188c, .C_ADDI4SPN (c 3, 28), .ITYPE (112, r 2, r 11, .ADDI)⟩,
   ⟨40, .compressed 0x18b0, .C_ADDI4SPN (c 4, 30), .ITYPE (120, r 2, r 12, .ADDI)⟩,
   ⟨42, .base (jumpWord immediate), .JAL (jumpOffset immediate, r 1), .JAL (jumpOffset immediate, r 1)⟩,
   ⟨46, .compressed 0x7566, .C_LDSP (15, r 10), .LOAD (120, r 2, r 10, false, 8)⟩,
   ⟨48, .compressed 0xcd19, .C_BEQZ (15, c 2), .BTYPE (30, r 0, r 10, .BEQ)⟩,
   ⟨50, .compressed 0x954a, .C_ADD (r 10, r 18), .RTYPE (r 18, r 10, r 10, .ADD)⟩,
   ⟨52, .base 0x16853283, .LOAD (360, r 10, r 5, false, 8), .LOAD (360, r 10, r 5, false, 8)⟩,
   ⟨56, .base 0x0084b303, .LOAD (8, r 9, r 6, false, 8), .LOAD (8, r 9, r 6, false, 8)⟩,
   ⟨60, .base 0x0062b3b3, .RTYPE (r 6, r 5, r 7, .SLTU), .RTYPE (r 6, r 5, r 7, .SLTU)⟩,
   ⟨64, .base 0x406282b3, .RTYPE (r 6, r 5, r 5, .SUB), .RTYPE (r 6, r 5, r 5, .SUB)⟩,
   ⟨68, .compressed 0x13fd, .C_ADDI ((-1), r 7), .ITYPE ((-1), r 7, r 7, .ADDI)⟩,
   ⟨70, .base 0x0072f2b3, .RTYPE (r 7, r 5, r 5, .AND), .RTYPE (r 7, r 5, r 5, .AND)⟩,
   ⟨74, .base 0x16553423, .STORE (360, r 5, r 10, 8), .STORE (360, r 5, r 10, 8)⟩,
   ⟨78, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨80, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨82, .compressed 0x6422, .C_LDSP (1, r 8), .LOAD (8, r 2, r 8, false, 8)⟩,
   ⟨84, .compressed 0x64c2, .C_LDSP (2, r 9), .LOAD (16, r 2, r 9, false, 8)⟩,
   ⟨86, .compressed 0x6962, .C_LDSP (3, r 18), .LOAD (24, r 2, r 18, false, 8)⟩,
   ⟨88, .compressed 0x7982, .C_LDSP (4, r 19), .LOAD (32, r 2, r 19, false, 8)⟩,
   ⟨90, .compressed 0x7a22, .C_LDSP (5, r 20), .LOAD (40, r 2, r 20, false, 8)⟩,
   ⟨92, .compressed 0x7ac2, .C_LDSP (6, r 21), .LOAD (48, r 2, r 21, false, 8)⟩,
   ⟨94, .compressed 0x7b62, .C_LDSP (7, r 22), .LOAD (56, r 2, r 22, false, 8)⟩,
   ⟨96, .compressed 0x6b86, .C_LDSP (8, r 23), .LOAD (64, r 2, r 23, false, 8)⟩,
   ⟨98, .compressed 0x6c26, .C_LDSP (9, r 24), .LOAD (72, r 2, r 24, false, 8)⟩,
   ⟨100, .compressed 0x6cc6, .C_LDSP (10, r 25), .LOAD (80, r 2, r 25, false, 8)⟩,
   ⟨102, .compressed 0x6d66, .C_LDSP (11, r 26), .LOAD (88, r 2, r 26, false, 8)⟩,
   ⟨104, .compressed 0x7d86, .C_LDSP (12, r 27), .LOAD (96, r 2, r 27, false, 8)⟩,
   ⟨106, .compressed 0x6109, .C_ADDI16SP (8), .ITYPE (128, r 2, r 2, .ADDI)⟩,
   ⟨108, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : BitVec 64) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 112

def siteAt (i : Fin 48) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : BitVec 64) (i : Fin 48) : BitVec 64 :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 48) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def prepare (base : Address) (i : Fin 48) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

theorem call_target (base : BitVec 64) :
    sitePC base 21 + (jumpOffset immediate).signExtend 64 = leaf base := by
  change base + 42#64 + (jumpOffset immediate).signExtend 64 = base + placement.delta
  rw [show (jumpOffset immediate).signExtend 64 = callDelta from placement.fits, callDelta,
    BitVec.add_assoc, BitVec.add_comm 42#64, BitVec.sub_add_cancel]

def expand : instruction → Option ExecutionResult
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | i => MplexHeader.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .RTYPE (src2, src1, dst, op) => execute_RTYPE src2 src1 dst op
  | i => Handle.RISCV64.executeScalar i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def fetchedStep (base : BitVec 64) (i : Fin 48) (s t : Machine) : Prop :=
  let sit := siteAt i
  s.regs.get? .PC = some (sitePC base i) ∧
    (LeanRV64D.Functions.fetch ()).run s =
      .ok (Handle.RISCV64.Encoding.fetchResult sit.encoding) s ∧
    sit.encoding.decode.run s = .ok sit.instr s ∧
    (retireDecoded sit.encoding.width sit.instr).run s = .ok true t


end Libp2p.QAcked.RISCV64
