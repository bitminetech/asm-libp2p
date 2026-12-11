import Models.MplexHeaderARM64
import Models.SlotARM64

namespace Libp2p.Peer.ARM64

open Arm64
open Libp2p.MplexHeader.ARM64 (branchImmediate branchDisplacement branchWord decode_branch)
open Libp2p.Slot.ARM64 (x2 x3 x4 x5)

private abbrev x9 : Reg := .gpr 9

class Placement where
  delta : BitVec 64
  fits : branchDisplacement (branchImmediate (delta - 44#64)) = delta - 44#64

variable [placement : Placement]

def callDelta : BitVec 64 := placement.delta - 44#64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xa9028be0, 0xaa0103e2, 0xf9429804,
   0xf9429c05, 0xa90117e4, 0xd2801704, 0xf90013e4, 0x910043e1,
   0x9100e3e3, branchWord (branchImmediate callDelta),
   0xf9401fe0, 0xb40000c0, 0xf94017e9, 0x8b000129, 0xb9400529,
   0x7100053f, 0x9a9f0000, 0xf9401be9, 0xf9000120, 0xaa1f03e0,
   0xa8c57bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 x2 (.Offset .sp 40),
   .logicalShift .W64 .ORR x2 .xzr .x1 .LSL 0,
   .ldr .W64 .X64 false x4 (.Offset .x0 1328),
   .ldr .W64 .X64 false x5 (.Offset .x0 1336),
   .stp .W64 x4 x5 (.Offset .sp 16),
   .moveWide .W64 .MOVZ x4 184 0,
   .str .X64 x4 (.Offset .sp 32),
   .addSubImm .W64 .ADD .x1 .sp 16 false,
   .addSubImm .W64 .ADD x3 .sp 56 false,
   .bl callDelta,
   .ldr .W64 .X64 false .x0 (.Offset .sp 56),
   .cbz .W64 false .x0 24,
   .ldr .W64 .X64 false x9 (.Offset .sp 40),
   .addSubShift .W64 .ADD x9 x9 .x0 .LSL 0,
   .ldr .W32 .W32 false x9 (.Offset x9 4),
   .addSubImm .W32 .SUBS .xzr x9 1 false,
   .condSelect .W64 .CSEL .x0 .x0 .xzr .EQ,
   .ldr .W64 .X64 false x9 (.Offset .sp 48),
   .str .X64 .x0 (.Offset x9 0),
   .logicalShift .W64 .ORR .x0 .xzr .xzr .LSL 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 80),
   .ret .lr]

abbrev Val := BitVec 64

def site (base : Val) (i : Nat) : Val := base + BitVec.ofNat 64 (4 * i)

def leaf (base : Val) : Val := base + placement.delta

def program (base : Val) : Program := Program.ofWords base words

def HasImage (base : Val) (memory : Memory) : Prop :=
  ∀ i : Fin 24,
    (site base i).toNat % 4 = 0 ∧ memory.canExec (site base i) 4 = true ∧
    memory.read32 (site base i) = words[i.val]!

theorem image_decode : words.map decode = instructions.map some := by
  simp only [words, instructions, List.map_cons, List.map_nil, decode_branch,
    show branchDisplacement (branchImmediate callDelta) = callDelta from placement.fits]
  rfl

theorem call_target (base : Val) : site base 11 + callDelta = leaf base := by
  change base + 44#64 + (placement.delta - 44#64) = base + placement.delta
  rw [BitVec.add_assoc, BitVec.add_comm 44#64, BitVec.sub_add_cancel]

theorem fetch {base : Val} {memory : Memory} (image : HasImage base memory) (i : Fin 24) :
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

end Libp2p.Peer.ARM64
