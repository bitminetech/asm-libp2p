import Arm64.Trusted.ISA.Semantics
import Reference.McTail

namespace Libp2p.McTail.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9430802, 0xf9430403, 0xf942bc04, 0xcb020063, 0x937ffc65,
   0x8a0400a5, 0x8b050063, 0xf942b804, 0xf942c405, 0x9b051064,
   0xcb0203e2, 0x937ffc42, 0x8a020084, 0x8a020063, 0xf9000024, 0xf9000423, 0xd2800000, 0xd65f03c0]

abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4
abbrev x5 : Reg := .gpr 5

def instructions : List Instr :=
  [.ldr .W64 .X64 false x2 (.Offset .x0 1552),
   .ldr .W64 .X64 false x3 (.Offset .x0 1544),
   .ldr .W64 .X64 false x4 (.Offset .x0 1400),
   .addSubShift .W64 .SUB x3 x3 x2 .LSL 0,
   .bitfield .W64 .SBFM x5 x3 63 63,
   .logicalShift .W64 .AND x5 x5 x4 .LSL 0,
   .addSubShift .W64 .ADD x3 x3 x5 .LSL 0,
   .ldr .W64 .X64 false x4 (.Offset .x0 1392),
   .ldr .W64 .X64 false x5 (.Offset .x0 1416),
   .dataProc3 .W64 .MADD x4 x3 x5 x4,
   .addSubShift .W64 .SUB x2 .xzr x2 .LSL 0,
   .bitfield .W64 .SBFM x2 x2 63 63,
   .logicalShift .W64 .AND x4 x4 x2 .LSL 0,
   .logicalShift .W64 .AND x3 x3 x2 .LSL 0,
   .str .X64 x4 (.Offset .x1 0),
   .str .X64 x3 (.Offset .x1 8),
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

end Libp2p.McTail.ARM64
