import Arm64.Trusted.ISA.Semantics
import Reference.QStreamOf

namespace Libp2p.QStreamOf.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400021, 0x2a0103e3, 0xf9429404, 0xeb04007f, 0x540001e2,
   0xf942e805, 0x8b050005, 0xb86378a3, 0xeb04007f, 0x54000142,
   0xf9429004, 0xd2802e05, 0x9b051063, 0x8b030004, 0xb9400485,
   0x34000085, 0xf9400885, 0xeb0100bf, 0x54000040, 0xd2800003,
   0xf9000043, 0xd2800000, 0xd65f03c0]

abbrev x1 : Reg := .gpr 1
abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4
abbrev x5 : Reg := .gpr 5

def instructions : List Instr :=
  [.ldr .W64 .X64 false x1 (.Offset x1 0),
   .logicalShift .W32 .ORR x3 .xzr x1 .LSL 0,
   .ldr .W64 .X64 false x4 (.Offset .x0 1320),
   .addSubShift .W64 .SUBS .xzr x3 x4 .LSL 0,
   .bCond .CS 60,
   .ldr .W64 .X64 false x5 (.Offset .x0 1488),
   .addSubShift .W64 .ADD x5 .x0 x5 .LSL 0,
   .ldr .W32 .W32 false x3 (.RegOffset x5 x3 .UXTX 2),
   .addSubShift .W64 .SUBS .xzr x3 x4 .LSL 0,
   .bCond .CS 40,
   .ldr .W64 .X64 false x4 (.Offset .x0 1312),
   .moveWide .W64 .MOVZ x5 368 0,
   .dataProc3 .W64 .MADD x3 x3 x5 x4,
   .addSubShift .W64 .ADD x4 .x0 x3 .LSL 0,
   .ldr .W32 .W32 false x5 (.Offset x4 4),
   .cbz .W32 false x5 16,
   .ldr .W64 .X64 false x5 (.Offset x4 16),
   .addSubShift .W64 .SUBS .xzr x5 x1 .LSL 0,
   .bCond .EQ 8,
   .moveWide .W64 .MOVZ x3 0 0,
   .str .X64 x3 (.Offset x2 0),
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

end Libp2p.QStreamOf.ARM64
