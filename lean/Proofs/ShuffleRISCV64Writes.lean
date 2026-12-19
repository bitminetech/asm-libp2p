import Proofs.RandomBlockRISCV64Equal

namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64
open Crypto.ARM64.Imported (canWrite_write8 canWrite_write32 canWrite_write64)

theorem afterInstruction (i : Instruction) (s : CPU) (p : Addr) (n : Nat)
    (h : s.mem.canWrite p n = true) : (i.step s).mem.canWrite p n = true := by
  rcases i with ⟨op,w⟩
  cases op <;> first | exact h | skip
  · rename_i width _ _ _
    cases width
    · exact (canWrite_write8 _ _ _ _ _).trans h
    · exact (canWrite_write32 _ _ _ _ _).trans h
    · exact (canWrite_write64 _ _ _ _ _).trans h
  · simp only [Instruction.step]
    split <;> exact h

theorem afterRun (base : Addr) (s out : CPU) (fuel : Nat)
    (ran : runUntilReturn base s fuel = some out)
    (p : Addr) (n : Nat) (h : s.mem.canWrite p n = true) : out.mem.canWrite p n = true := by
  induction fuel generalizing s with
  | zero => cases ran
  | succ k ih =>
    rw [runUntilReturn,checkedStep] at ran
    cases f : fetched base s with
    | none => simp [f] at ran
    | some i =>
      simp only [f] at ran
      split at ran
      · simp only [Bind.bind,Option.bind] at ran
        split at ran
        · obtain rfl := Option.some.inj ran
          exact afterInstruction i s p n h
        · exact ih _ ran (afterInstruction i s p n h)
      · cases ran

end Libp2p.Shuffle.RISCV64
