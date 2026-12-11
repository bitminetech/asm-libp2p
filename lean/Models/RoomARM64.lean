import Arm64.Trusted.ISA.Semantics
import Reference.Room

namespace Libp2p.Room.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400009, 0xf940080a, 0xf940002b, 0xf1006129, 0x9a8933e9, 0xeb0a0129,
   0x9a8933e9, 0xeb0b0129, 0x9a8933e9, 0xf9000049, 0xd2800000, 0xd65f03c0]

abbrev x9 : Reg := .gpr 9
abbrev x10 : Reg := .gpr 10
abbrev x11 : Reg := .gpr 11

def selectRoom : Instr := .condSelect .W64 .CSEL x9 .xzr x9 .CC

def instructions : List Instr :=
  [.ldr .W64 .X64 false x9 (.Offset .x0 0),
   .ldr .W64 .X64 false x10 (.Offset .x0 16),
   .ldr .W64 .X64 false x11 (.Offset .x1 0),
   .addSubImm .W64 .SUBS x9 x9 24 false, selectRoom,
   .addSubShift .W64 .SUBS x9 x9 x10 .LSL 0, selectRoom,
   .addSubShift .W64 .SUBS x9 x9 x11 .LSL 0, selectRoom,
   .str .X64 x9 (.Offset .x2 0), .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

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

end Libp2p.Room.ARM64
