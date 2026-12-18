import Models.MplexHeaderARM64
import UpstreamSHA.Models.ARM64SHA256Image
import Reference.PeerIdProto
import Proofs.Baseline

namespace Libp2p.PeerIdProto.ARM64

open Arm64
open MplexHeader.ARM64 (branchWord branchDisplacement decode_branch)

abbrev Relocation := BitVec 26

def sha (base : Word) (imm : Relocation) := base + 72 + branchDisplacement imm

def words (imm : Relocation) : List (BitVec 32) :=
  [0xa9bf7bfd, 0x910003fd, 0xf9400809, 0xf100a93f, 0x54000168, 0xd3481d29, 0xf9000029, 0xa941a809, 0xa900a829, 0xa942a809, 0xa901a829, 0xa943a809, 0xa902a829, 0xd2800000, 0x14000005, 0xd2e40249, 0xf9000029, 0x91002021, branchWord imm, 0xa8c17bfd, 0xd65f03c0]

def instructions (imm : Relocation) : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x9 (.Offset .x0 16),
   .addSubImm .W64 .SUBS .xzr .x9 42 false,
   .bCond .HI 44,
   .bitfield .W64 .UBFM .x9 .x9 8 7,
   .str .X64 .x9 (.Offset .x1 0),
   .ldp .W64 false .x9 .x10 (.Offset .x0 24),
   .stp .W64 .x9 .x10 (.Offset .x1 8),
   .ldp .W64 false .x9 .x10 (.Offset .x0 40),
   .stp .W64 .x9 .x10 (.Offset .x1 24),
   .ldp .W64 false .x9 .x10 (.Offset .x0 56),
   .stp .W64 .x9 .x10 (.Offset .x1 40),
   .moveWide .W64 .MOVZ .x0 0 0,
   .b 20,
   .moveWide .W64 .MOVZ .x9 8210 48,
   .str .X64 .x9 (.Offset .x1 0),
   .addSubImm .W64 .ADD .x1 .x1 8 false,
   .bl (branchDisplacement imm),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 16),
   .ret .lr]

def image (imm : Relocation) := Discv5.Baseline.arm64Image (words imm)
def calleeImage := Discv5.Baseline.arm64Image Crypto.ARM64.imageWords.toList
def linux : Relocation := 13218

def loaded (base : Word) (imm : Relocation) (memory : Memory) : Prop :=
  ∀ i : Fin 21, let pc := base + word (4 * i.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = (words imm)[i.val]!

set_option maxRecDepth 30000 in
theorem image_decode (imm : Relocation) :
    (words imm).map decode = (instructions imm).map some := by
  simp only [words, instructions, List.map_cons, List.map_nil, decode_branch]
  rfl

end Libp2p.PeerIdProto.ARM64
