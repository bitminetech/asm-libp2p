import Arm64.Trusted.ISA.Semantics
import Models.Handle

namespace Libp2p.Handle.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400023, 0xf9400424, 0xcb040064, 0xf9400821, 0x9b017c84, 0xd3459084,
   0xf8636803, 0xaa038084, 0xf9000044, 0xd2800000, 0xd65f03c0]

abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3
abbrev x4 : Reg := .gpr 4

def instructions : List Instr :=
  [.ldr .W64 .X64 false x3 (.Offset .x1 0),
   .ldr .W64 .X64 false x4 (.Offset .x1 8),
   .addSubShift .W64 .SUB x4 x3 x4 .LSL 0,
   .ldr .W64 .X64 false .x1 (.Offset .x1 16),
   .dataProc3 .W64 .MADD x4 x4 .x1 .xzr,
   .bitfield .W64 .UBFM x4 x4 5 36,
   .ldr .W64 .X64 false x3 (.RegOffset .x0 x3 .UXTX 0),
   .logicalShift .W64 .ORR x4 x4 x3 .LSL 32,
   .str .X64 x4 (.Offset x2 0),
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

end Libp2p.Handle.ARM64
