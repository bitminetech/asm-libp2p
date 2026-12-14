import Models.PartialFlagsARM64
import Models.TopicAtARM64
import Reference.SendsPartial

namespace Libp2p.SendsPartial.ARM64

open Arm64

abbrev Addr := BitVec 64
abbrev x1 : Reg := .x1
abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4
abbrev x5 : Reg := .gpr 5

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xa90107e0, 0xf90013e2, 0x9100a3e2, 0x97ffffcb,
   0xa94107e0, 0x91002021, 0x9100c3e2, 0x97ffea8b, 0xf9400be3, 0xa94297e4,
   0x8b050063, 0xf9400463, 0xd3420863, 0x8a440463, 0xf94013e2, 0xf9000043,
   0xd2800000, 0xa8c47bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 .x0 x1 (.Offset .sp 16),
   .str .X64 x2 (.Offset .sp 32),
   .addSubImm .W64 .ADD x2 .sp 40 false,
   .bl (-212),
   .ldp .W64 false .x0 x1 (.Offset .sp 16),
   .addSubImm .W64 .ADD x1 x1 8 false,
   .addSubImm .W64 .ADD x2 .sp 48 false,
   .bl (-21972),
   .ldr .W64 .X64 false x3 (.Offset .sp 16),
   .ldp .W64 false x4 x5 (.Offset .sp 40),
   .addSubShift .W64 .ADD x3 x3 x5 .LSL 0,
   .ldr .W64 .X64 false x3 (.Offset x3 8),
   .bitfield .W64 .UBFM x3 x3 2 2,
   .logicalShift .W64 .AND x3 x3 x4 .LSR 1,
   .ldr .W64 .X64 false x2 (.Offset .sp 32),
   .str .X64 x3 (.Offset x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 64),
   .ret .lr]

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

def flagsEntry (base : Addr) : Addr := base - 192
def topicEntry (base : Addr) : Addr := base - 21936
def flagsResume (base : Addr) : Addr := base + 24
def topicResume (base : Addr) : Addr := base + 40

def site (base : Addr) (i : Nat) : Addr := base + BitVec.ofNat 64 (4 * i)

def program (base : Addr) : Program := Program.ofWords base words [] noSyscalls

def HasImage (base : Addr) (memory : Memory) : Prop :=
  ∀ i : Fin 21,
    (site base i).toNat % 4 = 0 ∧ memory.canExec (site base i) 4 = true ∧
    memory.read32 (site base i) = words[i.val]!

theorem flags_target (base : Addr) : site base 5 + (-212#64) = flagsEntry base := by
  change base + 20#64 + (-212#64) = base - 192#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem topic_target (base : Addr) : site base 9 + (-21972#64) = topicEntry base := by
  change base + 36#64 + (-21972#64) = base - 21936#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem fetch {base : Addr} {memory : Memory} (image : HasImage base memory) (i : Fin 21) :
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

end Libp2p.SendsPartial.ARM64
