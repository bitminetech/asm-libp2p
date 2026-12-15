import Requirements.StreamRemoteFin

namespace Libp2p.StreamRemoteFin
variable {q : Request}

theorem flag4 (a : Word) : ((a &&& 16#64) ≠ 0#64) ↔ a.getLsbD 4 = true := by
  have mask : a &&& 16#64 = if a.getLsbD 4 then 16#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases isBit : i = 4
    · subst i
      cases a.getLsbD 4 <;> decide
    · have no : (16#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        change (16 : Nat).testBit i = false
        have yes : (16 : Nat) = 2^4 := rfl
        rw [yes, Nat.testBit_two_pow]
        simp [Ne.symm isBit]
      rw [no, Bool.and_false]
      cases a.getLsbD 4
      · simp
      · exact no.symm
  rw [mask]
  cases a.getLsbD 4 <;> decide

theorem flag6 (a : Word) : ((a &&& 64#64) ≠ 0#64) ↔ a.getLsbD 6 = true := by
  have mask : a &&& 64#64 = if a.getLsbD 6 then 64#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases isBit : i = 6
    · subst i
      cases a.getLsbD 6 <;> decide
    · have no : (64#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        change (64 : Nat).testBit i = false
        have yes : (64 : Nat) = 2^6 := rfl
        rw [yes, Nat.testBit_two_pow]
        simp [Ne.symm isBit]
      rw [no, Bool.and_false]
      cases a.getLsbD 6
      · simp
      · exact no.symm
  rw [mask]
  cases a.getLsbD 6 <;> decide

theorem flag7 (a : Word) : ((a &&& 128#64) ≠ 0#64) ↔ a.getLsbD 7 = true := by
  have mask : a &&& 128#64 = if a.getLsbD 7 then 128#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases isBit : i = 7
    · subst i
      cases a.getLsbD 7 <;> decide
    · have no : (128#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        change (128 : Nat).testBit i = false
        have yes : (128 : Nat) = 2^7 := rfl
        rw [yes, Nat.testBit_two_pow]
        simp [Ne.symm isBit]
      rw [no, Bool.and_false]
      cases a.getLsbD 7
      · simp
      · exact no.symm
  rw [mask]
  cases a.getLsbD 7 <;> decide

theorem outcome (q : Request) : Outcome q := by
  have test : ShellEvent.Fits q.action ↔ fits q := Iff.rfl
  have value : status q = (if ¬closed q ∧ needEOF q ∧ ¬fits q then 1 else 0) := by
    simp only [status,ShellEvent.status,test]
    repeat' split
    all_goals simp_all
  refine ⟨by rw [value];split <;> simp_all,by rw [value];split <;> simp,?_,?_,?_⟩
  · rw [value]; split
    · rename_i h
      intro _ M w s a m
      simp only [reference,if_neg h.1,if_pos h.2.1,if_neg h.2.2]
    simp
  · have eq : mirror q ↔ q.kind = 0 ∨ q.kind = 1 := by unfold mirror;bv_omega
    simp only [updated,marked,remote,sent,flag4,eq,show q.flags.getLsbD 4 = q.flags[4] from rfl]
    repeat' split
    all_goals simp
  · intro yes
    unfold fits room at yes
    exact ⟨by rw [ShellEvent.newCount,if_pos (test.mpr yes)];rfl,by omega⟩

theorem roomEq (v : Valid q) : word q.extent - (word q.offset + word q.count) = word (room q) := by
  have h : cursor q ≤ q.extent := v.within
  rw [show word q.offset + word q.count = word (cursor q) from (BitVec.ofNat_add ..).symm]
  unfold room word
  have eq : BitVec.ofNat 64 (q.extent - cursor q) + word (cursor q) = word q.extent := by
    unfold word; rw [←BitVec.ofNat_add,Nat.sub_add_cancel h]
  exact (congrArg (· - word (cursor q)) eq.symm).trans (BitVec.add_sub_cancel _ _)

theorem enough (v : Valid q) : ¬word (room q) < 24#64 ↔ fits q := by
  have limit : q.extent < 2^64 := v.sizeFits
  simp [fits,room,word,BitVec.lt_def,Nat.mod_eq_of_lt (show q.extent - cursor q < 2^64 by omega)]

theorem isApp (a : q.kind = 3#64) : ¬mirror q := by simp [mirror,a]
theorem counted (q : Request) : word q.count + 24#64 = word (q.count+24) := (BitVec.ofNat_add ..).symm
theorem destination (p : Word) (q : Request) :
    p + (word q.offset + word q.count) = dest p q := by
  unfold dest cursor word
  rw [BitVec.ofNat_add]

end Libp2p.StreamRemoteFin
