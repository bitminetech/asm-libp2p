import Arm64.Trusted.ISA.Semantics
import Reference.FanoutClearTopic

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xaa0003f3,
   0xa9405036, 0x8b140274, 0xd2800015, 0xf9429e69, 0xeb0902bf,
   0x54000242, 0xa9035bf5, 0xaa1303e0, 0x9100c3e1, 0x910103e2,
   0x97ffee21, 0xf94023e9, 0x8b090260, 0xf9400009, 0xf27e013f,
   0x540000c0, 0x927df929, 0xf9000009, 0xf9409689, 0xd1000529,
   0xf9009689, 0x910006b5, 0x17ffffed, 0xd2800000, 0xa9425bf5,
   0xa94153f3, 0xa8c57bfd, 0xd65f03c0]

abbrev x1 : Reg := .gpr 1
abbrev x2 : Reg := .gpr 2
abbrev x9 : Reg := .gpr 9
abbrev x19 : Reg := .gpr 19
abbrev x20 : Reg := .gpr 20
abbrev x21 : Reg := .gpr 21
abbrev x22 : Reg := .gpr 22

def leaf (base : BitVec 64) : BitVec 64 := base + (-18240#64)
def resume (base : BitVec 64) : BitVec 64 := base + 64

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .stp .W64 x19 x20 (.Offset .sp 16),
   .stp .W64 x21 x22 (.Offset .sp 32),
   .logicalShift .W64 .ORR x19 .xzr .x0 .LSL 0,
   .ldp .W64 false x22 x20 (.Offset x1 0),
   .addSubShift .W64 .ADD x20 x19 x20 .LSL 0,
   .moveWide .W64 .MOVZ x21 0 0,
   .ldr .W64 .X64 false x9 (.Offset x19 1336),
   .addSubShift .W64 .SUBS .xzr x21 x9 .LSL 0,
   .bCond .CS 72,
   .stp .W64 x21 x22 (.Offset .sp 48),
   .logicalShift .W64 .ORR .x0 .xzr x19 .LSL 0,
   .addSubImm .W64 .ADD x1 .sp 48 false,
   .addSubImm .W64 .ADD x2 .sp 64 false,
   .bl (-18300),
   .ldr .W64 .X64 false x9 (.Offset .sp 64),
   .addSubShift .W64 .ADD .x0 x19 x9 .LSL 0,
   .ldr .W64 .X64 false x9 (.Offset .x0 0),
   .logicalImm .W64 .ANDS .xzr x9 4,
   .bCond .EQ 24,
   .logicalImm .W64 .AND x9 x9 0xfffffffffffffffb,
   .str .X64 x9 (.Offset .x0 0),
   .ldr .W64 .X64 false x9 (.Offset x20 296),
   .addSubImm .W64 .SUB x9 x9 1 false,
   .str .X64 x9 (.Offset x20 296),
   .addSubImm .W64 .ADD x21 x21 1 false,
   .b (-76),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false x21 x22 (.Offset .sp 32),
   .ldp .W64 false x19 x20 (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 80),
   .ret .lr]

theorem call_target (base : BitVec 64) : base + 60#64 + (-18300#64) = leaf base := by
  rw [BitVec.add_assoc]
  congr 1

set_option maxRecDepth 12000 in
theorem decode_words : (words).map decode = (instructions).map some := by
  decide +kernel

def program (base : BitVec 64) : Program :=
  Program.ofWords base (words) [] noSyscalls

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin (words).length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = (words)[i.val]

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin (words).length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some ((instructions)[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode (words)[i.val] = some ((instructions)[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) (decode_words)
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < (instructions).length by exact i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes, ne_eq, not_true_eq_false]

end Libp2p.FanoutClearTopic.ARM64
