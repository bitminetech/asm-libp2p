import Requirements.GossipOutReady
import Proofs.GSSendSubWords
import Proofs.GSSendExtWords

namespace Libp2p.GossipOutReady

theorem bit (w : Word) (n : Nat) : (w >>> n) &&& 1 = GSSendSub.flag (w.getLsbD n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i = 0
  · subst i
    simp [GSSendSub.flag]
    cases w.getLsbD n <;> rfl
  have z : (1#64).getLsbD i = false := by
    change Nat.testBit (2^0) i = false
    exact Nat.testBit_two_pow_of_ne (Ne.symm h)
  simp only [BitVec.getLsbD_and,GSSendSub.flag]
  split <;> simp [z]

theorem outcome {q : Request} (v : Valid q) : Outcome q := by
  refine ⟨fun h => ⟨GSSendExt.outcome (v.extension h).2.2,(v.extension h).1⟩,?_⟩
  intro x h
  obtain ⟨peer,sub,_,ok⟩ := v.slots x h
  refine ⟨?_,fun nz => ⟨GSSendSub.outcome (ok nz),peer,sub⟩⟩
  have b := bit x.sub.flags 0
  rw [BitVec.ushiftRight_zero] at b
  unfold decision
  cases x.used
  · simp [GSSendSub.flag]
  · change (1 &&& x.sub.flags ≠ 0 ↔ true = true ∧ x.sub.flags.getLsbD 0 = true)
    rw [BitVec.and_comm,b]
    cases x.sub.flags.getLsbD 0 <;> decide

end Libp2p.GossipOutReady
