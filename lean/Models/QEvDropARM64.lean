import Arm64.Trusted.ISA.Semantics
import Reference.QEvDrop

namespace Libp2p.QEvDrop.ARM64

open Arm64

abbrev Addr := BitVec 64

def words : List (BitVec 32) :=
  [0xa9bb7bfd, 0x910003fd, 0xf9400021, 0xf9400804, 0x91006005,
   0xd2800003, 0xb40000e1, 0xeb04007f, 0x540000a2, 0xf86368a6,
   0x8b060063, 0xd1000421, 0x17fffffa, 0xcb030084, 0xf9000804,
   0x91006063, 0xaa0003e2, 0xd2800026, 0xa9017fe6, 0xd2800306,
   0xf2a00086, 0xf2c00006, 0xf2e00006, 0xa9020fe6, 0xd2800306,
   0xa90313e6, 0x910043e0, 0x910103e1, 0x97ffb39c, 0xa8c57bfd,
   0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-80)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false .x1 (.Offset .x1 0),
   .ldr .W64 .X64 false .x4 (.Offset .x0 16),
   .addSubImm .W64 .ADD .x5 .x0 24 false,
   .moveWide .W64 .MOVZ .x3 0 0,
   .cbz .W64 false .x1 28,
   .addSubShift .W64 .SUBS .xzr .x3 .x4 .LSL 0,
   .bCond .CS 20,
   .ldr .W64 .X64 false .x6 (.RegOffset .x5 .x3 .UXTX 0),
   .addSubShift .W64 .ADD .x3 .x3 .x6 .LSL 0,
   .addSubImm .W64 .SUB .x1 .x1 1 false,
   .b (-24),
   .addSubShift .W64 .SUB .x4 .x4 .x3 .LSL 0,
   .str .X64 .x4 (.Offset .x0 16),
   .addSubImm .W64 .ADD .x3 .x3 24 false,
   .logicalShift .W64 .ORR .x2 .xzr .x0 .LSL 0,
   .moveWide .W64 .MOVZ .x6 1 0,
   .stp .W64 .x6 .xzr (.Offset .sp 16),
   .moveWide .W64 .MOVZ .x6 24 0,
   .moveWide .W64 .MOVK .x6 4 16,
   .moveWide .W64 .MOVK .x6 0 32,
   .moveWide .W64 .MOVK .x6 0 48,
   .stp .W64 .x6 .x3 (.Offset .sp 32),
   .moveWide .W64 .MOVZ .x6 24 0,
   .stp .W64 .x6 .x4 (.Offset .sp 48),
   .addSubImm .W64 .ADD .x0 .sp 16 false,
   .addSubImm .W64 .ADD .x1 .sp 64 false,
   .bl (-78224),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 80),
   .ret .lr]

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

def callee (base : Addr) : Addr := base - 78112

def site (base : Addr) (index : Nat) : Addr := base + BitVec.ofNat 64 (4 * index)

def program (base : Addr) : Program := Program.ofWords base words [] noSyscalls

def HasImage (base : Addr) (memory : Memory) : Prop :=
  ∀ i : Fin 31,
    (site base i).toNat % 4 = 0 ∧ memory.canExec (site base i) 4 = true ∧
    memory.read32 (site base i) = words[i.val]!

theorem call_target (base : Addr) : site base 28 + (-78224#64) = callee base := by
  change base + 112#64 + (-78224#64) = base - 78112#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem fetch {base : Addr} {memory : Memory} (image : HasImage base memory) (i : Fin 31) :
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

end Libp2p.QEvDrop.ARM64
