import X86.Program
import Proofs.YamuxHeaderX86_64Bytes

namespace Libp2p.YamuxHeader.X86_64
open X86

def program (base : BitVec 64) : Program :=
  ⟨(List.zip offsets instructions).map (fun (offset, instr) => (base + BitVec.ofNat 64 offset, instr))⟩

/-- Instruction-index lookup, independent from the unresolved machine-byte decoder. -/
theorem program_at (base : BitVec 64) (i : Fin 14) :
    (program base).at? (base + BitVec.ofNat 64 (offsets[i.val]'(by exact i.isLt))) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨i, bound⟩ := i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i
  all_goals simp [program, Program.at?, offsets, instructions]

end Libp2p.YamuxHeader.X86_64
