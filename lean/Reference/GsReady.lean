import Reference.ShellRoom

namespace Libp2p.GsReady

export Libp2p.ShellRoom (InBytes)

/-- Classification of the two short-circuit gates in the pinned peer layout. -/
def readClass (state : BitVec 32) (flags : BitVec 64) : Nat :=
  if state ≠ 1 then 0 else if flags.getLsbD 1 then 2 else 1

/-- Readiness of the already selected peer's outbound GossipSub stream. -/
def reference (state : BitVec 32) (flags stream : BitVec 64) : BitVec 64 :=
  if state = 1 ∧ flags.getLsbD 1 = true ∧ stream ≠ -1 then 1 else 0

theorem flags_mask (f : BitVec 64) :
    f &&& 2#64 = if f.getLsbD 1 then 2#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and]
  by_cases h : i = 1
  · subst i
    cases f.getLsbD 1
    · simp only [Bool.false_and]
      rfl
    · simp only [Bool.true_and, ite_true]
  · have hp : (2#64).getLsbD i = false := by
      change Nat.testBit (2^1) i = false
      exact Nat.testBit_two_pow_of_ne (Ne.symm h)
    simp only [hp, Bool.and_false]
    cases f.getLsbD 1
    · simp
    · exact hp.symm

theorem sentinel (word : BitVec 64) : word + 1 = 0 ↔ word = -1 := by bv_omega

theorem reference_fits (state : BitVec 32) (flags stream : BitVec 64) :
    (reference state flags stream).toNat ≤ 1 := by
  unfold reference
  split <;> decide

theorem boundary_vectors :
    reference 0 2 0 = 0 ∧ reference 2 2 0 = 0 ∧ reference 0xffffffff 2 0 = 0 ∧
    reference 1 0 0 = 0 ∧ reference 1 0xfffffffffffffffd 0 = 0 ∧
    reference 1 2 (-1) = 0 ∧ reference 1 2 0 = 1 ∧
    reference 1 0xffffffffffffffff 0xfffffffffffffffe = 1 := by decide

end Libp2p.GsReady
