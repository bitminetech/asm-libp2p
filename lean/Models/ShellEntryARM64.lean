import Arm64.Trusted.ISA.Semantics

namespace Libp2p.ShellEntry.ARM64

open Arm64

/-- The same reached words are present on Linux, macOS and Windows. -/
def words : List (BitVec 32) :=
  [0xf9400021, 0x92407c21, 0xd2800005, 0xf9400403,
   0xeb03003f, 0x54000082, 0xf9402c03, 0xf9400c04,
   0x9b040c25, 0xf9000045, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x1 (.Offset .x1 0),
   .logicalImm .W64 .AND .x1 .x1 0xffffffff,
   .moveWide .W64 .MOVZ .x5 0 0,
   .ldr .W64 .X64 false .x3 (.Offset .x0 8),
   .addSubShift .W64 .SUBS .xzr .x1 .x3 .LSL 0,
   .bCond .CS 16,
   .ldr .W64 .X64 false .x3 (.Offset .x0 88),
   .ldr .W64 .X64 false .x4 (.Offset .x0 24),
   .dataProc3 .W64 .MADD .x5 .x1 .x4 .x3,
   .str .X64 .x5 (.Offset .x2 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

theorem decode_words : words.map decode = instructions.map some := by
  decide +kernel

def program (base : BitVec 64) : Program :=
  Program.ofWords base words [] noSyscalls

def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin words.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = words[i.val]

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_words
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes, ne_eq, not_true_eq_false]

end Libp2p.ShellEntry.ARM64
