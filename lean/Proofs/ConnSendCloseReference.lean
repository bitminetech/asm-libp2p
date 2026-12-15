import Requirements.ConnSendClose

namespace Libp2p.ConnSendClose
variable {q : Request}

theorem flag10 (a : Word) : ((a &&& 1024#64) ≠ 0#64) ↔ a.getLsbD 10 = true := by
  have mask : a &&& 1024#64 = if a.getLsbD 10 then 1024#64 else 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases isBit : i = 10
    · subst i
      cases a.getLsbD 10 <;> decide
    · have no : (1024#64).getLsbD i = false := by
        rw [BitVec.getLsbD_ofNat]
        simp only [hi, decide_true, Bool.true_and]
        change (1024 : Nat).testBit i = false
        have yes : (1024 : Nat) = 2^10 := rfl
        rw [yes, Nat.testBit_two_pow]
        simp [Ne.symm isBit]
      rw [no, Bool.and_false]
      cases a.getLsbD 10
      · simp
      · exact no.symm
  rw [mask]
  cases a.getLsbD 10 <;> decide


theorem quicBit (q : Request) : q.flags[10] = decide (quic q) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (flag10 _).symm

theorem outcome (q : Request) : Outcome q := by
  refine ⟨rfl,?_,?_,?_⟩
  · unfold updated
    repeat' split
    all_goals simp_all [cleared,pending]
  · intro i hi h
    have m : (512#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [hi, decide_true, Bool.true_and]
      change (512 : Nat).testBit i = false
      rw [show (512 : Nat) = 2^9 from rfl,Nat.testBit_two_pow]
      simp [Ne.symm h]
    have n : (0xfffffffffffffdff#64).getLsbD i = true := by
      change (~~~(512#64)).getLsbD i = true
      rw [BitVec.getLsbD_not,m];simp [hi]
    unfold updated
    repeat' split
    all_goals simp [pending,cleared,BitVec.getLsbD_and,BitVec.getLsbD_or,m,n]
  · intro yes
    have test : ShellEvent.Fits q.action ↔ fits q := Iff.rfl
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

theorem counted (q : Request) : word q.count + 24#64 = word (q.count+24) := (BitVec.ofNat_add ..).symm
theorem destination (p : Word) (q : Request) :
    p + (word q.offset + word q.count) = dest p q := by
  unfold dest cursor word
  rw [BitVec.ofNat_add]

theorem roomTest (v : Valid q) : (word (room q)).toNat < 24 ↔ ¬fits q := by
  rw [← enough v,(show ¬¬_ ↔ _ from Classical.not_not)];rfl

end Libp2p.ConnSendClose
