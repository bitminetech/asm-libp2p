import Models.MplexHeaderARM64
import Models.QStreamOfARM64

namespace Libp2p.QAcked.ARM64

open Arm64
open Libp2p.MplexHeader.ARM64 (branchImmediate branchDisplacement branchWord decode_branch)

private abbrev r (n : BitVec 5) : Reg := .gpr n

class Placement where
  delta : BitVec 64
  fits : branchDisplacement (branchImmediate (delta - 56#64)) = delta - 56#64

variable [placement : Placement]

def callDelta : BitVec 64 := placement.delta - 56#64

def words : List (BitVec 32) :=
  [0xa9b97bfd,
   0x910003fd,
   0xa90153f3,
   0xa9025bf5,
   0xa90363f7,
   0xa9046bf9,
   0xa90573fb,
   0xaa0003f3,
   0xaa0103f4,
   0xf9400260,
   0xf90033e0,
   0xaa1403e0,
   0x910183e1,
   0x9101a3e2,
   branchWord (branchImmediate callDelta),
   0xf94037e0,
   0xb4000100,
   0x8b000280,
   0xf940b409,
   0xf940066a,
   0xeb09015f,
   0x9a89314a,
   0xcb0a0129,
   0xf900b409,
   0xd2800000,
   0xa94573fb,
   0xa9446bf9,
   0xa94363f7,
   0xa9425bf5,
   0xa94153f3,
   0xa8c77bfd,
   0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-112)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 (r 19) (r 20) (.Offset .sp 16),
   .stp .W64 (r 21) (r 22) (.Offset .sp 32),
   .stp .W64 (r 23) (r 24) (.Offset .sp 48),
   .stp .W64 (r 25) (r 26) (.Offset .sp 64),
   .stp .W64 (r 27) (r 28) (.Offset .sp 80),
   .logicalShift .W64 .ORR (r 19) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (r 20) .xzr (r 1) .LSL 0,
   .ldr .W64 .X64 false .x0 (.Offset (r 19) 0),
   .str .X64 .x0 (.Offset .sp 96),
   .logicalShift .W64 .ORR .x0 .xzr (r 20) .LSL 0,
   .addSubImm .W64 .ADD (r 1) .sp 96 false,
   .addSubImm .W64 .ADD (r 2) .sp 104 false,
   .bl callDelta,
   .ldr .W64 .X64 false .x0 (.Offset .sp 104),
   .cbz .W64 false .x0 32,
   .addSubShift .W64 .ADD .x0 (r 20) .x0 .LSL 0,
   .ldr .W64 .X64 false (r 9) (.Offset .x0 360),
   .ldr .W64 .X64 false (r 10) (.Offset (r 19) 8),
   .addSubShift .W64 .SUBS .xzr (r 10) (r 9) .LSL 0,
   .condSelect .W64 .CSEL (r 10) (r 10) (r 9) .CC,
   .addSubShift .W64 .SUB (r 9) (r 9) (r 10) .LSL 0,
   .str .X64 (r 9) (.Offset .x0 360),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80),
   .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48),
   .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 112),
   .ret .lr]

abbrev Val := BitVec 64

def site (base : Val) (i : Nat) : Val := base + BitVec.ofNat 64 (4 * i)

def leaf (base : Val) : Val := base + placement.delta

def program (base : Val) : Program := Program.ofWords base words

def HasImage (base : Val) (memory : Memory) : Prop :=
  ∀ i : Fin 32,
    (site base i).toNat % 4 = 0 ∧ memory.canExec (site base i) 4 = true ∧
    memory.read32 (site base i) = words[i.val]!

theorem image_decode : words.map decode = instructions.map some := by
  simp only [words, instructions, List.map_cons, List.map_nil, decode_branch,
    show branchDisplacement (branchImmediate callDelta) = callDelta from placement.fits]
  rfl

theorem call_target (base : Val) : site base 14 + callDelta = leaf base := by
  change base + 56#64 + (placement.delta - 56#64) = base + placement.delta
  rw [BitVec.add_assoc, BitVec.add_comm 56#64, BitVec.sub_add_cancel]

theorem fetch {base : Val} {memory : Memory} (image : HasImage base memory) (i : Fin 32) :
    (program base).fetchMem memory (site base i) = some instructions[i.val]! := by
  obtain ⟨aligned, exec, bytes⟩ := image i
  have atSite := congrArg (fun is : List (Option Instr) => is[i.val]?) image_decode
  have wi : i.val < words.length := i.isLt
  have ii : i.val < instructions.length := i.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem wi, List.getElem?_eq_getElem ii,
    Option.map_some] at atSite
  have decoded : decode words[i.val]! = some instructions[i.val]! := by
    simpa only [getElem!_pos, wi, ii] using Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, exec, Bool.not_true, bytes, decoded,
    ne_eq, not_true_eq_false]

end Libp2p.QAcked.ARM64
