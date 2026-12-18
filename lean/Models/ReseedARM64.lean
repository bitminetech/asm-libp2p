import Models.MplexHeaderARM64
import UpstreamSHA.Models.ARM64SHA256Image
import Reference.Reseed
import Proofs.Baseline

namespace Libp2p.Reseed.ARM64

open Arm64
open MplexHeader.ARM64 (branchWord branchDisplacement decode_branch)

abbrev Relocation := BitVec 26

def sha (base : Word) (imm : Relocation) := base + 68 + branchDisplacement imm

def words (imm : Relocation) : List (BitVec 32) :=
  [0xa9bf7bfd, 0x910003fd, 0xd10183ff, 0xd2800b09, 0xd280030a, 0xa9002be9, 0xd2800809, 0xf9000be9, 0xa9402829, 0xa901abe9, 0xa9412829, 0xa902abe9, 0xa9402809, 0xa903abe9, 0xa9412809, 0xa904abe9, 0x910003e0, branchWord imm, 0x910183ff, 0xa8c17bfd, 0xd65f03c0]

def instructions (imm : Relocation) : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .addSubImm .W64 .SUB .sp .sp 96 false,
   .moveWide .W64 .MOVZ .x9 88 0,
   .moveWide .W64 .MOVZ .x10 24 0,
   .stp .W64 .x9 .x10 (.Offset .sp 0),
   .moveWide .W64 .MOVZ .x9 64 0,
   .str .X64 .x9 (.Offset .sp 16),
   .ldp .W64 false .x9 .x10 (.Offset .x1 0),
   .stp .W64 .x9 .x10 (.Offset .sp 24),
   .ldp .W64 false .x9 .x10 (.Offset .x1 16),
   .stp .W64 .x9 .x10 (.Offset .sp 40),
   .ldp .W64 false .x9 .x10 (.Offset .x0 0),
   .stp .W64 .x9 .x10 (.Offset .sp 56),
   .ldp .W64 false .x9 .x10 (.Offset .x0 16),
   .stp .W64 .x9 .x10 (.Offset .sp 72),
   .addSubImm .W64 .ADD .x0 .sp 0 false,
   .bl (branchDisplacement imm),
   .addSubImm .W64 .ADD .sp .sp 96 false,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 16),
   .ret .lr]

def image (imm : Relocation) := Discv5.Baseline.arm64Image (words imm)
def calleeImage := Discv5.Baseline.arm64Image Crypto.ARM64.imageWords.toList
def linux : Relocation := 32095

def loaded (base : Word) (imm : Relocation) (memory : Memory) : Prop :=
  ∀ i : Fin 21, let pc := base + word (4 * i.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = (words imm)[i.val]!

set_option maxRecDepth 30000 in
theorem image_decode (imm : Relocation) :
    (words imm).map decode = (instructions imm).map some := by
  simp only [words, instructions, List.map_cons, List.map_nil, decode_branch]
  rfl

end Libp2p.Reseed.ARM64
