import Models.ByteComparisonImages
import Models.ByteEqualityARM64

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event x5 x6 x7 clear)

abbrev framePointer : Reg := .x29

def words : List (BitVec 32) :=
  [0xa9bf7bfd, 0x910003fd, 0xa9421404, 0xeb05009f, 0x54000200, 0xa9401c06,
   0xeb0700c6, 0x54000163, 0xeb0400df, 0x54000123, 0xa9411c06, 0xeb0700c6,
   0x540000c3, 0xeb0500df, 0x54000083, 0xf900007f, 0xaa1f03e0, 0x14000004,
   0xd2800020, 0x14000002, 0x97ffffc8, 0xa8c17bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 framePointer .lr (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD framePointer .sp 0 false,
   .ldp .W64 false .x4 x5 (.Offset .x0 32), .addSubShift .W64 .SUBS .xzr .x4 x5 .LSL 0,
   .bCond .EQ 64,
   .ldp .W64 false x6 x7 (.Offset .x0 0), .addSubShift .W64 .SUBS x6 x6 x7 .LSL 0,
   .bCond .CC 44, .addSubShift .W64 .SUBS .xzr x6 .x4 .LSL 0, .bCond .CC 36,
   .ldp .W64 false x6 x7 (.Offset .x0 16), .addSubShift .W64 .SUBS x6 x6 x7 .LSL 0,
   .bCond .CC 24, .addSubShift .W64 .SUBS .xzr x6 x5 .LSL 0, .bCond .CC 16,
   .str .X64 .xzr (.Offset .x3 0), clear .x0, .b 16,
   .moveWide .W64 .MOVZ .x0 1 0, .b 8, .bl (-224),
   .ldp .W64 false framePointer .lr (.PostIndex .sp 16), .ret .lr]

abbrev Site := Fin 23

def pcAt (base : Address) (site : Site) : Address := base + BitVec.ofNat 64 (4 * site.val)

def callee (base : Address) : Address := base - 144#64

def program (base : Address) : Program := Program.ofWords (callee base) (ByteEquality.ARM64.words ++ words)

def ImageLoaded (base : Address) (mem : Memory) : Prop :=
  ∀ i : Site, (pcAt base i).toNat % 4 = 0 ∧ mem.canExec (pcAt base i) 4 = true ∧
    mem.read32 (pcAt base i) = words[i.val]!

theorem image_bytes : arm64Bytes = words.flatMap (fun (w : BitVec 32) =>
    [w.toNat.toUInt8, (w >>> 8).toNat.toUInt8, (w >>> 16).toNat.toUInt8,
     (w >>> 24).toNat.toUInt8]) := by decide +kernel

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

theorem call_target (base : Address) : pcAt base 20 + (-224#64) = callee base := by
  change (base + 80) + (-224) = base - 144#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem fetch_instruction {base : Address} {mem : Memory}
    (loaded : ImageLoaded base mem) (i : Site) :
    (program base).fetchMem mem (pcAt base i) = some (instructions[i.val]'i.isLt) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'i.isLt) := by
    have atSite := congrArg (fun is : List (Option Instr) => is[i.val]?) image_decode
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word,
    ne_eq, not_true_eq_false, getElem!_pos words i.val i.isLt]
  exact decodes

end Libp2p.ByteComparison.ARM64
