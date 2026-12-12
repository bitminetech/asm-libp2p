import Models.QEventARM64
import Reference.QReset

namespace Libp2p.QReset.ARM64

open Arm64
open QEvent.ARM64 (x1 x2)

abbrev Addr := BitVec 64
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xf9400023, 0xa9028fe0, 0xd28000c3,
   0xd2800404, 0xa90113e3, 0x910043e1, 0x910083e2, 0x97ffffbb,
   0xb50000a0, 0xf94013e2, 0xa94293e3, 0x8b020063, 0xf9000864,
   0xa8c47bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 .x29 .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD .x29 .sp 0 false,
   .ldr .W64 .X64 false x3 (.Offset x1 0),
   .stp .W64 .x0 x3 (.Offset .sp 40),
   .moveWide .W64 .MOVZ x3 6 0,
   .moveWide .W64 .MOVZ x4 32 0,
   .stp .W64 x3 x4 (.Offset .sp 16),
   .addSubImm .W64 .ADD x1 .sp 16 false,
   .addSubImm .W64 .ADD x2 .sp 32 false,
   .bl (-276),
   .cbz .W64 true .x0 20,
   .ldr .W64 .X64 false x2 (.Offset .sp 32),
   .ldp .W64 false x3 x4 (.Offset .sp 40),
   .addSubShift .W64 .ADD x3 x3 x2 .LSL 0,
   .str .X64 x4 (.Offset x3 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 64),
   .ret .lr]

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

def callee (base : Addr) : Addr := base - 240

def resume (base : Addr) : Addr := base + 40

def site (base : Addr) (i : Nat) : Addr := base + BitVec.ofNat 64 (4 * i)

def program (base : Addr) : Program := Program.ofWords base words [] noSyscalls

def HasImage (base : Addr) (memory : Memory) : Prop :=
  ∀ i : Fin 17,
    (site base i).toNat % 4 = 0 ∧ memory.canExec (site base i) 4 = true ∧
    memory.read32 (site base i) = words[i.val]!

theorem call_target (base : Addr) : site base 9 + (-276#64) = callee base := by
  change base + 36#64 + (-276#64) = base - 240#64
  rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem fetch {base : Addr} {memory : Memory} (image : HasImage base memory) (i : Fin 17) :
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

end Libp2p.QReset.ARM64
