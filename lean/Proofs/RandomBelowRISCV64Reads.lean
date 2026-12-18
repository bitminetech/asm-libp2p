import Proofs.RandomBlockRISCV64Equal

namespace Libp2p.RandomBelow.RISCV64
open Crypto.RISCV64
open Crypto.ARM64.Imported (canRead_write8 canRead_write32 canRead_write64)

theorem afterInstruction (i : Instruction) (s : CPU) (p : Addr) (n : Nat)
    (h : s.mem.canRead p n = true) : (i.step s).mem.canRead p n = true := by
  rcases i with ⟨op,w⟩
  cases op <;> first | exact h | skip
  · rename_i width _ _ _
    cases width
    · exact canRead_write8 _ _ _ _ _ h
    · exact canRead_write32 _ _ _ _ _ h
    · exact canRead_write64 _ _ _ _ _ h
  · simp only [Instruction.step]
    split <;> exact h

theorem afterRun (base : Addr) (s out : CPU) (fuel : Nat)
    (ran : runUntilReturn base s fuel = some out)
    (p : Addr) (n : Nat) (h : s.mem.canRead p n = true) : out.mem.canRead p n = true := by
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

end Libp2p.RandomBelow.RISCV64
