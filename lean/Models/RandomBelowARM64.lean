import Models.MplexHeaderARM64
import UpstreamSHA.Models.ARM64SHA256Image
import Reference.RandomBelow
import Proofs.Baseline

namespace Libp2p.RandomBelow.ARM64

open Arm64
open MplexHeader.ARM64 (branchWord branchDisplacement decode_branch)

abbrev Relocation := BitVec 26

def draw (base : Word) (imm : Relocation) := base + 20 + branchDisplacement imm

def words (imm : Relocation) : List (BitVec 32) :=
  [0xa9bf7bfd, 0x910003fd, 0xd100c3ff, 0xf90013e1, 0x910003e1, branchWord imm, 0xf94013e1, 0xf94003e2, 0xf9400023, 0xd2800004, 0xd2800805, 0xd37ffc46, 0x8b020042, 0x8b040084, 0x8b060084, 0xeb030086, 0x9a863084, 0xf10004a5, 0x54ffff21, 0xf9000024, 0x9100c3ff, 0xa8c17bfd, 0xd65f03c0]

def instructions (imm : Relocation) : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .addSubImm .W64 .SUB .sp .sp 48 false,
   .str .X64 .x1 (.Offset .sp 32),
   .addSubImm .W64 .ADD .x1 .sp 0 false,
   .bl (branchDisplacement imm),
   .ldr .W64 .X64 false .x1 (.Offset .sp 32),
   .ldr .W64 .X64 false .x2 (.Offset .sp 0),
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .moveWide .W64 .MOVZ .x4 0 0,
   .moveWide .W64 .MOVZ .x5 64 0,
   .bitfield .W64 .UBFM .x6 .x2 63 63,
   .addSubShift .W64 .ADD .x2 .x2 .x2 .LSL 0,
   .addSubShift .W64 .ADD .x4 .x4 .x4 .LSL 0,
   .addSubShift .W64 .ADD .x4 .x4 .x6 .LSL 0,
   .addSubShift .W64 .SUBS .x6 .x4 .x3 .LSL 0,
   .condSelect .W64 .CSEL .x4 .x4 .x6 .CC,
   .addSubImm .W64 .SUBS .x5 .x5 1 false,
   .bCond .NE (-28),
   .str .X64 .x4 (.Offset .x1 0),
   .addSubImm .W64 .ADD .sp .sp 48 false,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 16),
   .ret .lr]

def image (imm : Relocation) := Discv5.Baseline.arm64Image (words imm)
def linux : Relocation := 67108751

def loaded (base : Word) (imm : Relocation) (memory : Memory) : Prop :=
  ∀ i : Fin 23, let pc := base + word (4 * i.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = (words imm)[i.val]!

set_option maxRecDepth 30000 in
theorem image_decode (imm : Relocation) :
    (words imm).map decode = (instructions imm).map some := by
  simp only [words, instructions, List.map_cons, List.map_nil, decode_branch]
  rfl

end Libp2p.RandomBelow.ARM64
