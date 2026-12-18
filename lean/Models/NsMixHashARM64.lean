import Models.MplexHeaderARM64
import UpstreamSHA.Models.ARM64SHA256Image
import Reference.NsMixHash
import Proofs.Baseline

namespace Libp2p.NsMixHash.ARM64

open Arm64
open MplexHeader.ARM64 (branchWord branchDisplacement decode_branch)

abbrev Relocation := BitVec 26

def sha (base : Word) (imm : Relocation) := base + 24 + branchDisplacement imm

def words (imm : Relocation) : List (BitVec 32) :=
  [0xa9bf7bfd, 0x910003fd, 0xa9402829, 0xa901a809, 0xa9412829, 0xa902a809, branchWord imm, 0xa8c17bfd, 0xd65f03c0]

def instructions (imm : Relocation) : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldp .W64 false .x9 .x10 (.Offset .x1 0),
   .stp .W64 .x9 .x10 (.Offset .x0 24),
   .ldp .W64 false .x9 .x10 (.Offset .x1 16),
   .stp .W64 .x9 .x10 (.Offset .x0 40),
   .bl (branchDisplacement imm),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 16),
   .ret .lr]

def image (imm : Relocation) := Discv5.Baseline.arm64Image (words imm)
def calleeImage := Discv5.Baseline.arm64Image Crypto.ARM64.imageWords.toList
def linux : Relocation := 30710

def loaded (base : Word) (imm : Relocation) (memory : Memory) : Prop :=
  ∀ i : Fin 9, let pc := base + word (4 * i.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = (words imm)[i.val]!

set_option maxRecDepth 30000 in
theorem image_decode (imm : Relocation) :
    (words imm).map decode = (instructions imm).map some := by
  simp only [words, instructions, List.map_cons, List.map_nil, decode_branch]
  rfl

end Libp2p.NsMixHash.ARM64
