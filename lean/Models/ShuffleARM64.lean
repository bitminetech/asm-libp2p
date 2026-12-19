import Models.MplexHeaderARM64
import UpstreamSHA.Models.ARM64SHA256Image
import Reference.Shuffle
import Proofs.Baseline

namespace Libp2p.Shuffle.ARM64

open Arm64
open MplexHeader.ARM64 (branchWord branchDisplacement decode_branch)

abbrev Relocation := BitVec 26

def draw (base : Word) (imm : Relocation) := base + 60 + branchDisplacement imm

def words (imm : Relocation) : List (BitVec 32) :=
  [0xa9bf7bfd, 0x910003fd, 0xd10083ff, 0xf9400023, 0xf9400424, 0x8b030803, 0xf90007e2, 0xf9000be3, 0xf100049f, 0x540001e9, 0xf90003e4, 0xd1000484, 0xf9000fe4, 0xf94007e0, 0x910003e1, branchWord imm, 0xf94003e2, 0xf9400be3, 0xf9400fe4, 0xb8627865, 0xb8647866, 0xb8227866, 0xb8247865, 0x17fffff1, 0xd2800000, 0x910083ff, 0xa8c17bfd, 0xd65f03c0]

def instructions (imm : Relocation) : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .addSubImm .W64 .SUB .sp .sp 32 false,
   .ldr .W64 .X64 false .x3 (.Offset .x1 0),
   .ldr .W64 .X64 false .x4 (.Offset .x1 8),
   .addSubShift .W64 .ADD .x3 .x0 .x3 .LSL 2,
   .str .X64 .x2 (.Offset .sp 8),
   .str .X64 .x3 (.Offset .sp 16),
   .addSubImm .W64 .SUBS .xzr .x4 1 false,
   .bCond .LS 60,
   .str .X64 .x4 (.Offset .sp 0),
   .addSubImm .W64 .SUB .x4 .x4 1 false,
   .str .X64 .x4 (.Offset .sp 24),
   .ldr .W64 .X64 false .x0 (.Offset .sp 8),
   .addSubImm .W64 .ADD .x1 .sp 0 false,
   .bl (branchDisplacement imm),
   .ldr .W64 .X64 false .x2 (.Offset .sp 0),
   .ldr .W64 .X64 false .x3 (.Offset .sp 16),
   .ldr .W64 .X64 false .x4 (.Offset .sp 24),
   .ldr .W32 .W32 false .x5 (.RegOffset .x3 .x2 .UXTX 2),
   .ldr .W32 .W32 false .x6 (.RegOffset .x3 .x4 .UXTX 2),
   .str .W32 .x6 (.RegOffset .x3 .x2 .UXTX 2),
   .str .W32 .x5 (.RegOffset .x3 .x4 .UXTX 2),
   .b (-60),
   .moveWide .W64 .MOVZ .x0 0 0,
   .addSubImm .W64 .ADD .sp .sp 32 false,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 16),
   .ret .lr]

def image (imm : Relocation) := Discv5.Baseline.arm64Image (words imm)
def linux : Relocation := 67093085

def loaded (base : Word) (imm : Relocation) (memory : Memory) : Prop :=
  ∀ i : Fin 28, let pc := base + word (4 * i.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = (words imm)[i.val]!

set_option maxRecDepth 30000 in
theorem image_decode (imm : Relocation) :
    (words imm).map decode = (instructions imm).map some := by
  simp only [words, instructions, List.map_cons, List.map_nil, decode_branch]
  rfl

end Libp2p.Shuffle.ARM64
