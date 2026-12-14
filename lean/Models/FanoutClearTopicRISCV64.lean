import Models.PeerTopicAtRISCV64
import Models.QResetRISCV64
import Reference.FanoutClearTopic

noncomputable section

namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Encoding Site Machine)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def leaf (base : Address) : Address := base + (-13696#64)
def resume (base : Address) : Address := base + 48

def sites : List Site :=
  [⟨0, .compressed 0x7139, .C_ADDI16SP (-4), .ITYPE (-64, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xe426, .C_SDSP (1, r 9), .STORE (8, r 9, r 2, 8)⟩,
   ⟨6, .compressed 0xe84a, .C_SDSP (2, r 18), .STORE (16, r 18, r 2, 8)⟩,
   ⟨8, .compressed 0xec4e, .C_SDSP (3, r 19), .STORE (24, r 19, r 2, 8)⟩,
   ⟨10, .compressed 0xf052, .C_SDSP (4, r 20), .STORE (32, r 20, r 2, 8)⟩,
   ⟨12, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨14, .base 0x0005ba03, .LOAD (0, r 11, r 20, false, 8), .LOAD (0, r 11, r 20, false, 8)⟩,
   ⟨18, .base 0x0085b903, .LOAD (8, r 11, r 18, false, 8), .LOAD (8, r 11, r 18, false, 8)⟩,
   ⟨22, .compressed 0x9926, .C_ADD (r 18, r 9), .RTYPE (r 9, r 18, r 18, .ADD)⟩,
   ⟨24, .compressed 0x4981, .C_LI (0, r 19), .ITYPE (0, r 0, r 19, .ADDI)⟩,
   ⟨26, .base 0x5384b283, .LOAD (1336, r 9, r 5, false, 8), .LOAD (1336, r 9, r 5, false, 8)⟩,
   ⟨30, .base 0x0259fd63, .BTYPE (58, r 5, r 19, .BGEU), .BTYPE (58, r 5, r 19, .BGEU)⟩,
   ⟨34, .compressed 0xf44e, .C_SDSP (5, r 19), .STORE (40, r 19, r 2, 8)⟩,
   ⟨36, .compressed 0xf852, .C_SDSP (6, r 20), .STORE (48, r 20, r 2, 8)⟩,
   ⟨38, .compressed 0x8526, .C_MV (r 10, r 9), .RTYPE (r 9, r 0, r 10, .ADD)⟩,
   ⟨40, .compressed 0x102c, .C_ADDI4SPN (c 3, 10), .ITYPE (40, r 2, r 11, .ADDI)⟩,
   ⟨42, .compressed 0x1830, .C_ADDI4SPN (c 4, 14), .ITYPE (56, r 2, r 12, .ADDI)⟩,
   ⟨44, .base 0xa55fc0ef, .JAL (-13740, r 1), .JAL (-13740, r 1)⟩,
   ⟨48, .compressed 0x72e2, .C_LDSP (7, r 5), .LOAD (56, r 2, r 5, false, 8)⟩,
   ⟨50, .base 0x00548533, .RTYPE (r 5, r 9, r 10, .ADD), .RTYPE (r 5, r 9, r 10, .ADD)⟩,
   ⟨54, .base 0x00053283, .LOAD (0, r 10, r 5, false, 8), .LOAD (0, r 10, r 5, false, 8)⟩,
   ⟨58, .base 0x0042f313, .ITYPE (4, r 5, r 6, .ANDI), .ITYPE (4, r 5, r 6, .ANDI)⟩,
   ⟨62, .base 0x00030b63, .BTYPE (22, r 0, r 6, .BEQ), .BTYPE (22, r 0, r 6, .BEQ)⟩,
   ⟨66, .base 0xffb2f293, .ITYPE (-5, r 5, r 5, .ANDI), .ITYPE (-5, r 5, r 5, .ANDI)⟩,
   ⟨70, .base 0x00553023, .STORE (0, r 5, r 10, 8), .STORE (0, r 5, r 10, 8)⟩,
   ⟨74, .base 0x12893283, .LOAD (296, r 18, r 5, false, 8), .LOAD (296, r 18, r 5, false, 8)⟩,
   ⟨78, .compressed 0x12fd, .C_ADDI (-1, r 5), .ITYPE (-1, r 5, r 5, .ADDI)⟩,
   ⟨80, .base 0x12593423, .STORE (296, r 5, r 18, 8), .STORE (296, r 5, r 18, 8)⟩,
   ⟨84, .compressed 0x0985, .C_ADDI (1, r 19), .ITYPE (1, r 19, r 19, .ADDI)⟩,
   ⟨86, .compressed 0xb7d1, .C_J (-30), .JAL (-60, r 0)⟩,
   ⟨88, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨90, .compressed 0x7a02, .C_LDSP (4, r 20), .LOAD (32, r 2, r 20, false, 8)⟩,
   ⟨92, .compressed 0x69e2, .C_LDSP (3, r 19), .LOAD (24, r 2, r 19, false, 8)⟩,
   ⟨94, .compressed 0x6942, .C_LDSP (2, r 18), .LOAD (16, r 2, r 18, false, 8)⟩,
   ⟨96, .compressed 0x64a2, .C_LDSP (1, r 9), .LOAD (8, r 2, r 9, false, 8)⟩,
   ⟨98, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨100, .compressed 0x6121, .C_ADDI16SP 4, .ITYPE (64, r 2, r 2, .ADDI)⟩,
   ⟨102, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def image : List (BitVec 8) := sites.flatMap (·.encoding.bytes)

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i, i < image.length → mapping.byteAt (base + BitVec.ofNat 64 i) = image[i]!

def executableExtent : Nat := 106

def siteAt (i : Fin 39) : Site := sites[i.val]'(by exact i.isLt)

def sitePC (base : Address) (i : Fin 39) : Address :=
  base + BitVec.ofNat 64 (siteAt i).offset

def sequential (base : Address) (i : Fin 39) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def prepare (base : Address) (i : Fin 39) (s : Machine) : Machine :=
  put s .nextPC (sequential base i)

theorem call_target (base : Address) : sitePC base 18 + (-13740#64) = leaf base := by
  change base + 44#64 + (-13740#64) = base + (-13696#64)
  rw [BitVec.add_assoc]
  congr 1

def expand : instruction → Option ExecutionResult
  | .C_J off => some (execute_C_J off)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | i => QReset.RISCV64.expand i

end Libp2p.FanoutClearTopic.RISCV64
