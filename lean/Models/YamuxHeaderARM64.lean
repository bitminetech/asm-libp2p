import Arm64.Trusted.ISA.Semantics

namespace Libp2p.YamuxHeader.ARM64

open Arm64

/-- The helper's instruction words, excluding alignment padding after `ret`. -/
def words : List (BitVec 32) :=
  [0xf9400009, 0xf940002a, 0xf940004b, 0xf940006c,
   0x3900009f, 0x39000489, 0x5ac0054a, 0x7900048a,
   0x5ac0096b, 0xb900048b, 0x5ac0098c, 0xb900088c,
   0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x0 0),
   .ldr .W64 .X64 false .x10 (.Offset .x1 0),
   .ldr .W64 .X64 false .x11 (.Offset .x2 0),
   .ldr .W64 .X64 false .x12 (.Offset .x3 0),
   .str .B8 .xzr (.Offset .x4 0),
   .str .B8 .x9 (.Offset .x4 1),
   .dataProc1 .W32 .REV16 .x10 .x10,
   .str .H16 .x10 (.Offset .x4 2),
   .dataProc1 .W32 .REV .x11 .x11,
   .str .W32 .x11 (.Offset .x4 4),
   .dataProc1 .W32 .REV .x12 .x12,
   .str .W32 .x12 (.Offset .x4 8),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

/-- The pinned decoder recognizes each machine word as the stated instruction. -/
theorem decode_words : words.map decode = instructions.map some := by
  decide +kernel

def program (base : BitVec 64) : Program :=
  Program.ofWords base words [] noSyscalls

/-- The named words are executable, aligned and loaded at the given address. -/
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
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

end Libp2p.YamuxHeader.ARM64
