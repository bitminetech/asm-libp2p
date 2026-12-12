import Arm64.Trusted.ISA.Semantics
import Reference.SeenDelivered

namespace Libp2p.SeenDelivered.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xf9400403, 0xf9400004, 0xb4000123, 0x78402425, 0xeb0400bf, 0x54000060,
   0xd1000463, 0x17fffffb, 0xd2800025, 0xf9000045, 0x14000002, 0xf900005f,
   0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldr .W64 .X64 false .x3 (.Offset .x0 8),
   .ldr .W64 .X64 false .x4 (.Offset .x0 0),
   .cbz .W64 false .x3 36,
   .ldr .W32 .H16 false .x5 (.PostIndex .x1 2),
   .addSubShift .W64 .SUBS .xzr .x5 .x4 .LSL 0,
   .bCond .EQ 12, .addSubImm .W64 .SUB .x3 .x3 1 false,
   .b (-20), .moveWide .W64 .MOVZ .x5 1 0, .str .X64 .x5 (.Offset .x2 0),
   .b 8, .str .X64 .xzr (.Offset .x2 0), .moveWide .W64 .MOVZ .x0 0 0,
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

end Libp2p.SeenDelivered.ARM64
