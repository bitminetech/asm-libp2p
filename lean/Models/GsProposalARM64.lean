import Arm64.Trusted.ISA.Semantics
import Reference.GsProposal

namespace Libp2p.GsProposal.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9414009, 0xf941580a, 0xf940002b, 0x8b0a0129, 0xeb0b0129, 0x9a9f2129, 0x1000010a,
   0x8b09114a, 0xf940014b, 0xf940054c, 0xf900004b, 0xf900044c, 0xd2800000, 0xd65f03c0]

abbrev x1 : Reg := .gpr 1
abbrev x2 : Reg := .gpr 2
abbrev x9 : Reg := .gpr 9
abbrev x10 : Reg := .gpr 10
abbrev x11 : Reg := .gpr 11
abbrev x12 : Reg := .gpr 12

def instructions : List Instr :=
  [.ldr .W64 .X64 false x9 (.Offset .x0 640),
   .ldr .W64 .X64 false x10 (.Offset .x0 688),
   .ldr .W64 .X64 false x11 (.Offset x1 0),
   .addSubShift .W64 .ADD x9 x9 x10 .LSL 0,
   .addSubShift .W64 .SUBS x9 x9 x11 .LSL 0,
   .condSelect .W64 .CSEL x9 x9 .xzr .CS,
   .adr false x10 32,
   .addSubShift .W64 .ADD x10 x10 x9 .LSL 4,
   .ldr .W64 .X64 false x11 (.Offset x10 0),
   .ldr .W64 .X64 false x12 (.Offset x10 8),
   .str .X64 x11 (.Offset x2 0),
   .str .X64 x12 (.Offset x2 8),
   .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

def literalOffset : Nat := 56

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

end Libp2p.GsProposal.ARM64
