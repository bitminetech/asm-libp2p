import Arm64.Trusted.ISA.Semantics
import Reference.MuxRst

namespace Libp2p.MuxRst.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400002, 0xf100185f, 0x540000c2, 0xb9400021, 0x91002003,
   0xb8227861, 0x91000442, 0xf9000002, 0xd2800000, 0xd65f03c0]

abbrev x1 : Reg := .gpr 1
abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3

def instructions : List Instr :=
  [.ldr .W64 .X64 false x2 (.Offset .x0 0),
   .addSubImm .W64 .SUBS .xzr x2 6 false,
   .bCond .CS 24,
   .ldr .W32 .W32 false x1 (.Offset x1 0),
   .addSubImm .W64 .ADD x3 .x0 8 false,
   .str .W32 x1 (.RegOffset x3 x2 .UXTX 2),
   .addSubImm .W64 .ADD x2 x2 1 false,
   .str .X64 x2 (.Offset .x0 0),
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

end Libp2p.MuxRst.ARM64
