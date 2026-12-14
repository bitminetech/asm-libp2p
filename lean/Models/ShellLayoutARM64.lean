import Arm64.Trusted.ISA.Semantics

namespace Libp2p.ShellLayout.ARM64

open Arm64

/-- The same reached words are present on Linux, macOS and Windows. -/
def words : List (BitVec 32) :=
  [0xf9400002, 0xf9400403, 0xb4000342, 0xd2a00029, 0xeb09005f,
   0x540002e8, 0xd2820009, 0xeb09007f, 0x54000283, 0xd2a80009,
   0xeb09007f, 0x54000228, 0x91001c63, 0x927df063, 0x91008064,
   0xd2802105, 0x91006046, 0xd2800209, 0x9b0914c6, 0x9b041847,
   0xf9000027, 0xf9000422, 0xf9000823, 0xf9000c24, 0xf9001025, 0xf9001426,
   0xd2800000, 0xd65f03c0, 0xd2800040, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x2 (.Offset .x0 0),
   .ldr .W64 .X64 false .x3 (.Offset .x0 8),
   .cbz .W64 false .x2 104,
   .moveWide .W64 .MOVZ .x9 1 16,
   .addSubShift .W64 .SUBS .xzr .x2 .x9 .LSL 0,
   .bCond .HI 92,
   .moveWide .W64 .MOVZ .x9 4096 0,
   .addSubShift .W64 .SUBS .xzr .x3 .x9 .LSL 0,
   .bCond .CC 80,
   .moveWide .W64 .MOVZ .x9 16384 16,
   .addSubShift .W64 .SUBS .xzr .x3 .x9 .LSL 0,
   .bCond .HI 68,
   .addSubImm .W64 .ADD .x3 .x3 7 false,
   .logicalImm .W64 .AND .x3 .x3 0xfffffffffffffff8,
   .addSubImm .W64 .ADD .x4 .x3 32 false,
   .moveWide .W64 .MOVZ .x5 264 0,
   .addSubImm .W64 .ADD .x6 .x2 24 false,
   .moveWide .W64 .MOVZ .x9 16 0,
   .dataProc3 .W64 .MADD .x6 .x6 .x9 .x5,
   .dataProc3 .W64 .MADD .x7 .x2 .x4 .x6,
   .str .X64 .x7 (.Offset .x1 0),
   .str .X64 .x2 (.Offset .x1 8),
   .str .X64 .x3 (.Offset .x1 16),
   .str .X64 .x4 (.Offset .x1 24),
   .str .X64 .x5 (.Offset .x1 32),
   .str .X64 .x6 (.Offset .x1 40),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 2 0,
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

end Libp2p.ShellLayout.ARM64
