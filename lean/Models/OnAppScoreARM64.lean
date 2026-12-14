import Models.MplexHeaderARM64
import Models.PeerARM64

namespace Libp2p.OnAppScore.ARM64

open Arm64
open Libp2p.MplexHeader.ARM64 (branchImmediate branchDisplacement branchWord decode_branch)
open Libp2p.Slot.ARM64 (x2 x3 x4 x5)

abbrev x6 : Reg := .gpr 6

class Placement where
  delta : BitVec 64
  fits : branchDisplacement (branchImmediate (delta - 16#64)) = delta - 16#64

variable [placement : Placement]

def callDelta : BitVec 64 := placement.delta - 16#64

def words : List (BitVec 32) :=
  [0xa9bd7bfd, 0x910003fd, 0xa90107e0, 0x910083e2,
   branchWord (branchImmediate callDelta), 0xf94013e3, 0xb40000a3,
   0xa94117e4, 0xf94004a6, 0x8b030084, 0xf9003c86, 0xaa1f03e0,
   0xa8c37bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-48)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .addSubImm .W64 .ADD x2 .sp 32 false,
   .bl callDelta,
   .ldr .W64 .X64 false x3 (.Offset .sp 32),
   .cbz .W64 false x3 20,
   .ldp .W64 false x4 x5 (.Offset .sp 16),
   .ldr .W64 .X64 false x6 (.Offset x5 8),
   .addSubShift .W64 .ADD x4 x4 x3 .LSL 0,
   .str .X64 x6 (.Offset x4 120),
   .logicalShift .W64 .ORR .x0 .xzr .xzr .LSL 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 48),
   .ret .lr]

abbrev Val := BitVec 64

def site (base : Val) (i : Nat) : Val := base + BitVec.ofNat 64 (4 * i)

def leaf (base : Val) : Val := base + placement.delta

def program (base : Val) : Program := Program.ofWords base words

def HasImage (base : Val) (memory : Memory) : Prop :=
  ∀ i : Fin 14,
    (site base i).toNat % 4 = 0 ∧ memory.canExec (site base i) 4 = true ∧
    memory.read32 (site base i) = words[i.val]!

theorem image_decode : words.map decode = instructions.map some := by
  simp only [words, instructions, List.map_cons, List.map_nil, decode_branch,
    show branchDisplacement (branchImmediate callDelta) = callDelta from placement.fits]
  rfl

theorem call_target (base : Val) : site base 4 + callDelta = leaf base := by
  change base + 16#64 + (placement.delta - 16#64) = base + placement.delta
  rw [BitVec.add_assoc, BitVec.add_comm 16#64, BitVec.sub_add_cancel]

theorem fetch {base : Val} {memory : Memory} (image : HasImage base memory) (i : Fin 14) :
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

end Libp2p.OnAppScore.ARM64
