import Arm64.Trusted.ISA.Semantics
import Reference.QConnOf

namespace Libp2p.QConnOf.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400021, 0x2a0103e3, 0xf9428c04, 0xeb04007f, 0x54000242,
   0xf942ec05, 0x8b050005, 0xb86378a6, 0xeb0400df, 0x540001a2,
   0xf9428807, 0xd280d208, 0x9b081cc7, 0x8b070008, 0xb9400509,
   0x340000e9, 0xf9400509, 0xf276013f, 0x54000080, 0xf9434109,
   0xeb01013f, 0x54000040, 0xd2800007, 0xf9000047, 0xd2800000,
   0xd65f03c0]

abbrev x1 : Reg := .gpr 1
abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4
abbrev x5 : Reg := .gpr 5
abbrev x6 : Reg := .gpr 6
abbrev x7 : Reg := .gpr 7
abbrev x8 : Reg := .gpr 8
abbrev x9 : Reg := .gpr 9

def instructions : List Instr :=
  [.ldr .W64 .X64 false x1 (.Offset x1 0),
   .logicalShift .W32 .ORR x3 .xzr x1 .LSL 0,
   .ldr .W64 .X64 false x4 (.Offset .x0 1304),
   .addSubShift .W64 .SUBS .xzr x3 x4 .LSL 0,
   .bCond .CS 72,
   .ldr .W64 .X64 false x5 (.Offset .x0 1496),
   .addSubShift .W64 .ADD x5 .x0 x5 .LSL 0,
   .ldr .W32 .W32 false x6 (.RegOffset x5 x3 .UXTX 2),
   .addSubShift .W64 .SUBS .xzr x6 x4 .LSL 0,
   .bCond .CS 52,
   .ldr .W64 .X64 false x7 (.Offset .x0 1296),
   .moveWide .W64 .MOVZ x8 1680 0,
   .dataProc3 .W64 .MADD x7 x6 x8 x7,
   .addSubShift .W64 .ADD x8 .x0 x7 .LSL 0,
   .ldr .W32 .W32 false x9 (.Offset x8 4),
   .cbz .W32 false x9 28,
   .ldr .W64 .X64 false x9 (.Offset x8 8),
   .logicalImm .W64 .ANDS .xzr x9 1024,
   .bCond .EQ 16,
   .ldr .W64 .X64 false x9 (.Offset x8 1664),
   .addSubShift .W64 .SUBS .xzr x9 x1 .LSL 0,
   .bCond .EQ 8,
   .moveWide .W64 .MOVZ x7 0 0,
   .str .X64 x7 (.Offset x2 0),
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

end Libp2p.QConnOf.ARM64
