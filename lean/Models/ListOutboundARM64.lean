import Arm64.Trusted.ISA.Semantics
import Reference.ListOutbound

namespace Libp2p.ListOutbound.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400021, 0xb8617800, 0xf9429841, 0x8b010041, 0xd2801702, 0x9b020400,
   0xf9402400, 0x92400000, 0xf9000060, 0xd2800000, 0xd65f03c0]

abbrev x2 : Reg := .gpr 2
abbrev x3 : Reg := .gpr 3

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x1 (.Offset .x1 0),
   .ldr .W32 .W32 false .x0 (.RegOffset .x0 .x1 .UXTX 2),
   .ldr .W64 .X64 false .x1 (.Offset x2 1328),
   .addSubShift .W64 .ADD .x1 x2 .x1 .LSL 0,
   .moveWide .W64 .MOVZ x2 184 0,
   .dataProc3 .W64 .MADD .x0 .x0 x2 .x1,
   .ldr .W64 .X64 false .x0 (.Offset .x0 72),
   .logicalImm .W64 .AND .x0 .x0 1,
   .str .X64 .x0 (.Offset x3 0),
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

end Libp2p.ListOutbound.ARM64
