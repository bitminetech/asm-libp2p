import Models.CopyARM64
import Models.QEventARM64
import Reference.OutDrop

namespace Libp2p.OutDrop.ARM64

open Arm64
open QEvent.ARM64 (x1 x2)

abbrev Addr := BitVec 64
abbrev x9 : Reg := .gpr 9
abbrev x10 : Reg := .gpr 10
abbrev x11 : Reg := .gpr 11

def words : List (BitVec 32) :=
  [0xa9ba7bfd,
   0x910003fd,
   0xf9400009,
   0xf940002a,
   0xf10c015f,
   0x54000248,
   0xeb0a013f,
   0x54000208,
   0xcb09014a,
   0xa904abe1,
   0xd280002b,
   0xa9017feb,
   0xd280600b,
   0xa90227eb,
   0xa9032bff,
   0x91002022,
   0x910103e1,
   0x910043e0,
   0x97ffd282,
   0xb50000a0,
   0xa944abe9,
   0xf900012a,
   0x14000002,
   0xd2800020,
   0xa8c67bfd,
   0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false x9 (.Offset .x0 0),
   .ldr .W64 .X64 false x10 (.Offset x1 0),
   .addSubImm .W64 .SUBS .xzr x10 768 false,
   .bCond .HI 72,
   .addSubShift .W64 .SUBS .xzr x9 x10 .LSL 0,
   .bCond .HI 64,
   .addSubShift .W64 .SUB x10 x10 x9 .LSL 0,
   .stp .W64 x1 x10 (.Offset .sp 72),
   .moveWide .W64 .MOVZ x11 1 0,
   .stp .W64 x11 .xzr (.Offset .sp 16),
   .moveWide .W64 .MOVZ x11 768 0,
   .stp .W64 x11 x9 (.Offset .sp 32),
   .stp .W64 .xzr x10 (.Offset .sp 48),
   .addSubImm .W64 .ADD x2 x1 8 false,
   .addSubImm .W64 .ADD x1 .sp 64 false,
   .addSubImm .W64 .ADD .x0 .sp 16 false,
   .bl (-46584),
   .cbz .W64 true .x0 20,
   .ldp .W64 false x9 x10 (.Offset .sp 72),
   .str .X64 x10 (.Offset x9 0),
   .b 8,
   .moveWide .W64 .MOVZ .x0 1 0,
   .ldp .W64 false .x29 .lr (.PostIndex .sp 96),
   .ret .lr]

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

def callee (base : Addr) : Addr := base - 46512

def resume (base : Addr) : Addr := base + 76

def site (base : Addr) (i : Nat) : Addr := base + BitVec.ofNat 64 (4 * i)

def program (base : Addr) : Program := Program.ofWords base words [] noSyscalls

def HasImage (base : Addr) (memory : Memory) : Prop :=
  ∀ i : Fin 26,
    (site base i).toNat % 4 = 0 ∧ memory.canExec (site base i) 4 = true ∧
    memory.read32 (site base i) = words[i.val]!

theorem call_target (base : Addr) : site base 18 + (-46584#64) = callee base := by
  change base + 72#64 + (-46584#64) = base - 46512#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem fetch {base : Addr} {memory : Memory} (image : HasImage base memory) (i : Fin 26) :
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

end Libp2p.OutDrop.ARM64
