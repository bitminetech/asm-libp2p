import Arm64.Trusted.ISA.Semantics
import Models.DecayImage
import Proofs.Baseline

namespace Libp2p.Decay.ARM64

open Arm64

def words : List (BitVec 32) :=
  [0xfd400001, 0xfd400020, 0x1e600821, 0xfd400042, 0x1e60c023,
   0x1e622060, 0x54000045, 0x9e6703e1, 0xfd000001, 0xd2800000, 0xd65f03c0]

def instructions : List Instr :=
  [.ldrSimd .D64 1 (.Offset .x0 0),
   .ldrSimd .D64 0 (.Offset .x1 0),
   .fpDataProc2 1 0 0 1 1,
   .ldrSimd .D64 2 (.Offset (.gpr 2) 0),
   .fpDataProc1 1 1 1 3,
   .fpCompare 1 2 0 3 0,
   .bCond .PL 8,
   .fmovGprVec true 1 0 7 31 1,
   .strSimd .D64 1 (.Offset .x0 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

theorem linked_words : Discv5.Baseline.arm64Image words = image := by
  decide +kernel

theorem decode_words : words.map decode = instructions.map some := by
  decide +kernel

def program (base : BitVec 64) : Program := Program.ofWords base words [] noSyscalls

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

end Libp2p.Decay.ARM64
