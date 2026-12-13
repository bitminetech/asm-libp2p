import Arm64.Trusted.ISA.Semantics
import Reference.StreamAppend

namespace Libp2p.StreamAppend.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400022, 0xf9400421, 0x8b020002, 0x8b010005, 0xf9403043, 0xf9403446,
   0xf94004a4, 0xb100047f, 0x54000061, 0xf9002c41, 0x14000003, 0x8b030003,
   0xf9000061, 0xf9003041, 0x8b0400c6, 0xf9003446, 0xd2800000, 0xd65f03c0]

abbrev x1 : Reg := .gpr 1
abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4
abbrev x5 : Reg := .gpr 5
abbrev x6 : Reg := .gpr 6

def instructions : List Instr :=
  [.ldr .W64 .X64 false x2 (.Offset x1 0),
   .ldr .W64 .X64 false x1 (.Offset x1 8),
   .addSubShift .W64 .ADD x2 .x0 x2 .LSL 0,
   .addSubShift .W64 .ADD x5 .x0 x1 .LSL 0,
   .ldr .W64 .X64 false x3 (.Offset x2 96),
   .ldr .W64 .X64 false x6 (.Offset x2 104),
   .ldr .W64 .X64 false x4 (.Offset x5 8),
   .addSubImm .W64 .ADDS .xzr x3 1 false,
   .bCond .NE 12,
   .str .X64 x1 (.Offset x2 88), .b 12,
   .addSubShift .W64 .ADD x3 .x0 x3 .LSL 0,
   .str .X64 x1 (.Offset x3 0),
   .str .X64 x1 (.Offset x2 96),
   .addSubShift .W64 .ADD x6 x6 x4 .LSL 0,
   .str .X64 x6 (.Offset x2 104), .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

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

end Libp2p.StreamAppend.ARM64
