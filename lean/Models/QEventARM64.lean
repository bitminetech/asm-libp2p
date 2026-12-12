import Arm64.Trusted.ISA.Semantics
import Reference.QEvent

namespace Libp2p.QEvent.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400029, 0xf940042a, 0xf940000b, 0xf940080c, 0xd100616b,
   0xcb0c016b, 0xeb0a017f, 0x54000183, 0x9100618d, 0x8b0d000e,
   0x8b0a018c, 0xf900080c, 0x8b0a01cf, 0xf81f81ff, 0xf90001ca,
   0xf90005c9, 0xf900004d, 0xd2800000, 0xd65f03c0, 0xd2800020, 0xd65f03c0]

abbrev x1 : Reg := .gpr 1
abbrev x2 : Reg := .gpr 2
abbrev x9 : Reg := .gpr 9
abbrev x10 : Reg := .gpr 10
abbrev x11 : Reg := .gpr 11
abbrev x12 : Reg := .gpr 12
abbrev x13 : Reg := .gpr 13
abbrev x14 : Reg := .gpr 14
abbrev x15 : Reg := .gpr 15

def instructions : List Instr :=
  [.ldr .W64 .X64 false x9 (.Offset x1 0),
   .ldr .W64 .X64 false x10 (.Offset x1 8),
   .ldr .W64 .X64 false x11 (.Offset .x0 0),
   .ldr .W64 .X64 false x12 (.Offset .x0 16),
   .addSubImm .W64 .SUB x11 x11 24 false,
   .addSubShift .W64 .SUB x11 x11 x12 .LSL 0,
   .addSubShift .W64 .SUBS .xzr x11 x10 .LSL 0,
   .bCond .CC 48,
   .addSubImm .W64 .ADD x13 x12 24 false,
   .addSubShift .W64 .ADD x14 .x0 x13 .LSL 0,
   .addSubShift .W64 .ADD x12 x12 x10 .LSL 0,
   .str .X64 x12 (.Offset .x0 16),
   .addSubShift .W64 .ADD x15 x14 x10 .LSL 0,
   .str .X64 .xzr (.UnscaledOffset x15 (0#64 - 8)),
   .str .X64 x10 (.Offset x14 0),
   .str .X64 x9 (.Offset x14 8),
   .str .X64 x13 (.Offset x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 1 0,
   .ret .lr]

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

end Libp2p.QEvent.ARM64
