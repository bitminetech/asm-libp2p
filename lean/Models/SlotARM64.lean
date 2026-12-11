import Arm64.Trusted.ISA.Semantics
import Reference.Slot

namespace Libp2p.Slot.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400044, 0x2a0403e5, 0xf9400426, 0xd2800007, 0xeb0600bf, 0x54000162,
   0xf9400826, 0xf9400028, 0x9b0620a5, 0xf8656806, 0xd360fc84, 0x6b0400df,
   0x54000081, 0xd360fcc6, 0xb4000046, 0xaa0503e7, 0xf9000067, 0xd2800000, 0xd65f03c0]

abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4
abbrev x5 : Reg := .gpr 5
abbrev x6 : Reg := .gpr 6
abbrev x7 : Reg := .gpr 7
abbrev x8 : Reg := .gpr 8

def instructions : List Instr :=
  [.ldr .W64 .X64 false x4 (.Offset x2 0),
   .logicalShift .W32 .ORR x5 .xzr x4 .LSL 0,
   .ldr .W64 .X64 false x6 (.Offset .x1 8),
   .moveWide .W64 .MOVZ x7 0 0,
   .addSubShift .W64 .SUBS .xzr x5 x6 .LSL 0,
   .bCond .CS 44,
   .ldr .W64 .X64 false x6 (.Offset .x1 16),
   .ldr .W64 .X64 false x8 (.Offset .x1 0),
   .dataProc3 .W64 .MADD x5 x5 x6 x8,
   .ldr .W64 .X64 false x6 (.RegOffset .x0 x5 .UXTX 0),
   .bitfield .W64 .UBFM x4 x4 32 63,
   .addSubShift .W32 .SUBS .xzr x6 x4 .LSL 0,
   .bCond .NE 16,
   .bitfield .W64 .UBFM x6 x6 32 63,
   .cbz .W64 false x6 8,
   .logicalShift .W64 .ORR x7 .xzr x5 .LSL 0,
   .str .X64 x7 (.Offset x3 0),
   .moveWide .W64 .MOVZ .x0 0 0,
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

end Libp2p.Slot.ARM64
