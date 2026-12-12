import Arm64.Trusted.ISA.Semantics
import Reference.IdLess

namespace Libp2p.IdLess.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400021, 0xf9400063, 0xaa0403e7, 0xeb03003f, 0x9a833024,
   0xb4000104, 0x38401405, 0x38401446, 0x6b0600bf, 0x54000103,
   0x540000a8, 0xd1000484, 0x17fffff9, 0xeb03003f, 0x54000063,
   0xd2800005, 0x14000002, 0xd2800025, 0xf90000e5, 0xd2800000,
   0xd65f03c0]

abbrev x1 : Reg := .gpr 1
abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4
abbrev x5 : Reg := .gpr 5
abbrev x6 : Reg := .gpr 6
abbrev x7 : Reg := .gpr 7

def instructions : List Instr :=
  [.ldr .W64 .X64 false x1 (.Offset x1 0),
   .ldr .W64 .X64 false x3 (.Offset x3 0),
   .logicalShift .W64 .ORR x7 .xzr x4 .LSL 0,
   .addSubShift .W64 .SUBS .xzr x1 x3 .LSL 0,
   .condSelect .W64 .CSEL x4 x1 x3 .CC,
   .cbz .W64 false x4 32,
   .ldr .W32 .B8 false x5 (.PostIndex .x0 1),
   .ldr .W32 .B8 false x6 (.PostIndex x2 1),
   .addSubShift .W32 .SUBS .xzr x5 x6 .LSL 0,
   .bCond .CC 32,
   .bCond .HI 20,
   .addSubImm .W64 .SUB x4 x4 1 false,
   .b (-28),
   .addSubShift .W64 .SUBS .xzr x1 x3 .LSL 0,
   .bCond .CC 12,
   .moveWide .W64 .MOVZ x5 0 0,
   .b 8,
   .moveWide .W64 .MOVZ x5 1 0,
   .str .X64 x5 (.Offset x7 0),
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

end Libp2p.IdLess.ARM64
