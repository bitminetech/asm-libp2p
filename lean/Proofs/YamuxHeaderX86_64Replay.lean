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

/-- Execute a decoded prefix; program lookup is established separately. -/
def executePrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => step (instructions[n]?.getD ⟨.ret, 1⟩) (executePrefix s n)

def PrefixReady (base : BitVec 64) (s : Cpu) (n : Nat) : Prop :=
  ∀ k, k < n → (executePrefix s k).ms = none ∧
    (executePrefix s k).rip = base + BitVec.ofNat 64 (offsets[k]?.getD 0)

theorem replayPrefix {base : BitVec 64} {s : Cpu} {n : Nat}
    (bound : n ≤ 14) (ready : PrefixReady base s n) :
    runP (program base) n s = executePrefix s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have boundN : n < 14 := by omega
    have prior : PrefixReady base s n := fun k hk => ready k (by omega)
    obtain ⟨running, pc⟩ := ready n (by omega)
    rw [runP_add, runP_succ, runP_zero, ih (by omega) prior]
    have fetched := program_at base ⟨n, boundN⟩
    have hi : n < instructions.length := by simpa [instructions] using boundN
    have ho : n < offsets.length := by simpa [offsets] using boundN
    change (program base).at? (base + BitVec.ofNat 64 (offsets[n]'(ho))) = some (instructions[n]'(hi)) at fetched
    simp only [List.getElem?_eq_getElem ho, Option.getD_some] at pc
    simp only [executePrefix, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [stepP, Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, if_false, pc, fetched]

theorem executePrefix_complete (s : Cpu) : executePrefix s 14 = executeCall s := by rfl

end Libp2p.YamuxHeader.X86_64
