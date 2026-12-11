import Arm64.Trusted.ISA.Semantics
import Reference.McArgs

namespace Libp2p.McArgs.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf942c005, 0xf9000025, 0xf942bc05, 0xd37ff8a5, 0xf9000045, 0xf942b805,
    0xf9000065, 0xf942c405, 0xf9000085, 0xd2800000, 0xd65f03c0]

abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4
abbrev x5 : Reg := .gpr 5

def instructions : List Instr :=
  [.ldr .W64 .X64 false x5 (.Offset .x0 1408),
    .str .X64 x5 (.Offset .x1 0),
    .ldr .W64 .X64 false x5 (.Offset .x0 1400),
    .bitfield .W64 .UBFM x5 x5 63 62,
    .str .X64 x5 (.Offset x2 0),
    .ldr .W64 .X64 false x5 (.Offset .x0 1392),
    .str .X64 x5 (.Offset x3 0),
    .ldr .W64 .X64 false x5 (.Offset .x0 1416),
    .str .X64 x5 (.Offset x4 0),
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

end Libp2p.McArgs.ARM64
