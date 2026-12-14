import Models.ByteComparisonARM64

namespace Libp2p.MsIs.ARM64

open Arm64
open Libp2p.ByteEquality.ARM64 (Address)
private abbrev x9 : Reg := .gpr 9
private abbrev x10 : Reg := .gpr 10
private abbrev x11 : Reg := .gpr 11
private abbrev x12 : Reg := .gpr 12

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xf9400049, 0xf900007f, 0xf102013f, 0x54000188, 0xf940080a, 0xf940040b, 0xcb0a016b, 0xd280110c, 0xa9012bec, 0xa9027fe9, 0xa90327eb, 0xaa0103e2, 0x91006001, 0x910043e0, 0x97ffe720, 0xd2800000, 0xa8c47bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false x9 (.Offset .x2 0),
   .str .X64 .xzr (.Offset .x3 0),
   .addSubImm .W64 .SUBS .xzr x9 128 false,
   .bCond .HI 48,
   .ldr .W64 .X64 false x10 (.Offset .x0 16),
   .ldr .W64 .X64 false x11 (.Offset .x0 8),
   .addSubShift .W64 .SUB x11 x11 x10 .LSL 0,
   .moveWide .W64 .MOVZ x12 136 0,
   .stp .W64 x12 x10 (.Offset .sp 16),
   .stp .W64 x9 .xzr (.Offset .sp 32),
   .stp .W64 x11 x9 (.Offset .sp 48),
   .logicalShift .W64 .ORR .x2 .xzr .x1 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x0 24 false,
   .addSubImm .W64 .ADD .x0 .sp 16 false,
   .bl (-25472),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 64),
   .ret .lr]

abbrev Site := Fin 20

def pcAt (base : Address) (site : Site) : Address := base + BitVec.ofNat 64 (4 * site.val)

def callee (base : Address) : Address := base - 25408#64

def program (base : Address) : Program := Program.ofWords base words

def ImageLoaded (base : Address) (mem : Memory) : Prop :=
  ∀ i : Site, (pcAt base i).toNat % 4 = 0 ∧ mem.canExec (pcAt base i) 4 = true ∧
    mem.read32 (pcAt base i) = words[i.val]!

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

theorem call_target (base : Address) : pcAt base 16 + (-25472#64) = callee base := by
  change (base + 64) + (-25472) = base - 25408#64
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

end Libp2p.MsIs.ARM64
