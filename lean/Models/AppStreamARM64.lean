import Models.MplexHeaderARM64
import Models.StreamARM64

namespace Libp2p.AppStream.ARM64

open Arm64
open Libp2p.MplexHeader.ARM64 (branchImmediate branchDisplacement branchWord decode_branch)
open Libp2p.Slot.ARM64 (x2 x3 x4 x5)

private abbrev x6 : Reg := .gpr 6

class Placement where
  delta : BitVec 64
  fits : branchDisplacement (branchImmediate (delta - 16#64)) = delta - 16#64

variable [placement : Placement]

def callDelta : BitVec 64 := placement.delta - 16#64

def words : List (BitVec 32) :=
  [0xa9bd7bfd, 0x910003fd, 0xa9010be0, 0x910083e2,
   branchWord (branchImmediate callDelta),
   0xa94113e3, 0xf94013e5, 0xb4000105, 0x8b050063,
   0xf9401066, 0xf1000cdf, 0x54000061, 0xf9400c66, 0x37380046,
   0xd2800005, 0xf9000085, 0xd2800000, 0xa8c37bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-48)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 x2 (.Offset .sp 16),
   .addSubImm .W64 .ADD x2 .sp 32 false,
   .bl callDelta,
   .ldp .W64 false x3 x4 (.Offset .sp 16),
   .ldr .W64 .X64 false x5 (.Offset .sp 32),
   .cbz .W64 false x5 32,
   .addSubShift .W64 .ADD x3 x3 x5 .LSL 0,
   .ldr .W64 .X64 false x6 (.Offset x3 32),
   .addSubImm .W64 .SUBS .xzr x6 3 false,
   .bCond .NE 12,
   .ldr .W64 .X64 false x6 (.Offset x3 24),
   .tbz .W32 true x6 7 8,
   .moveWide .W64 .MOVZ x5 0 0,
   .str .X64 x5 (.Offset x4 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 48),
   .ret .lr]

abbrev Val := BitVec 64

def site (base : Val) (i : Nat) : Val := base + BitVec.ofNat 64 (4 * i)

def leaf (base : Val) : Val := base + placement.delta

def program (base : Val) : Program := Program.ofWords base words

def HasImage (base : Val) (memory : Memory) : Prop :=
  ∀ i : Fin 19,
    (site base i).toNat % 4 = 0 ∧ memory.canExec (site base i) 4 = true ∧
    memory.read32 (site base i) = words[i.val]!

theorem image_decode : words.map decode = instructions.map some := by
  simp only [words, instructions, List.map_cons, List.map_nil, decode_branch,
    show branchDisplacement (branchImmediate callDelta) = callDelta from placement.fits]
  rfl

theorem call_target (base : Val) : site base 4 + callDelta = leaf base := by
  change base + 16#64 + (placement.delta - 16#64) = base + placement.delta
  rw [BitVec.add_assoc, BitVec.add_comm 16#64, BitVec.sub_add_cancel]

theorem fetch {base : Val} {memory : Memory} (image : HasImage base memory) (i : Fin 19) :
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

end Libp2p.AppStream.ARM64
