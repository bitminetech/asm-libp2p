import Proofs.CheckEventEdges1

namespace Libp2p.CheckEvent
set_option maxHeartbeats 4000000

private theorem more {k : Nat} (h : k+2 ≤ 128) : word (k+2) - 1#64 ≠ 0#64 := by
  intro z
  have eq := BitVec.sub_add_cancel (word (k+2)) 1#64
  rw [z,BitVec.zero_add,← BitVec.toNat_inj] at eq
  simp only [word, BitVec.toNat_ofNat] at eq
  omega

theorem letters (q : Input) (off n pos len : Nat) (start : 0 < len)
    (limit : len ≤ 128) (span : pos + len ≤ q.extent.toNat) :
    Reach q (.g65 off n pos len) (if clean q pos len then .g70 off n else .bad) (2*len) := by
  induction len generalizing pos with
  | zero => omega
  | succ k ih =>
    have safe : pos < q.extent.toNat := by omega
    by_cases newline : q.octet pos = 10
    · simp only [clean, newline, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false]
      exact (edge65T q off n pos (k+1) safe (by rw [newline]; rfl)).single.raise (by omega)
    have ordinary : (q.octet pos).setWidth 64 ≠ 10#64 := by
      intro eq
      have lowByte := congrArg (BitVec.setWidth 8) eq
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at lowByte
      exact newline lowByte
    have begin := edge65F q off n pos (k+1) safe ordinary
    rw [clean, show (q.octet pos != 10) = true from bne_iff_ne.mpr newline, Bool.true_and]
    cases k with
    | zero =>
      rw [clean, if_pos rfl]
      exact begin.pre (edge67F q off n pos 1 (by decide) (by decide)).single
    | succ j =>
      have continueLoop := edge67T q off n pos (j+2) (by omega) (more limit)
      exact (begin.pre (continueLoop.pre (ih (pos+1) (by omega) (by omega) (by omega)))).raise (by omega)

theorem names (q : Input) (off count : Nat) (start : 0 < count) (limit : count ≤ 4)
    (aligned : off % 8 = 0) (first : off ≤ q.size) (span : q.size ≤ q.extent.toNat) :
    Reach q (.g59 off count) (if proposals q off count then .g74 else .bad) (261*count) := by
  induction count generalizing off with
  | zero => omega
  | succ k ih =>
    have small : off < 2^64 := by have := q.extent.isLt; omega
    have bound : (word off).toNat = off := Nat.mod_eq_of_lt small
    have remaining : (q.event 0 - word off).toNat = q.size - off := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,bound]; exact first), bound]; rfl
    by_cases fits : off + 136 ≤ q.size
    · have step := edge59F q off (k+1) (by rw [BitVec.lt_def,remaining,BitVec.toNat_ofNat]; omega)
      have safe : off+8 ≤ q.extent.toNat ∧ off%8 = 0 := ⟨by omega,aligned⟩
      by_cases nonempty : 1 ≤ q.field off
      · have load := edge60F q off (k+1) safe (by
          rw [BitVec.lt_def,BitVec.toNat_ofNat]; unfold Input.field at nonempty; omega)
        by_cases sized : q.field off ≤ 128
        · have length := edge62F q off (k+1) (by
            rw [ge_iff_le,BitVec.le_def,BitVec.toNat_ofNat]; unfold Input.field at sized; omega)
          have loop := letters q off (k+1) (off+8) (q.field off) nonempty sized (by omega)
          have head := step.pre (load.pre (length.pre ((edge63 q off (k+1)).pre loop)))
          cases ok : clean q (off+8) (q.field off) with
          | false =>
            simp [proposals,fits,nonempty,sized,ok] at head ⊢
            exact head.raise (by omega)
          | true =>
            simp [proposals,fits,nonempty,sized,ok] at head ⊢
            cases k with
            | zero =>
              exact (head.chain (edge70F q off 1 (by decide) (by decide)).single).raise (by omega)
            | succ j =>
              have tail := ih (off+136) (by omega) (by omega) (by omega) fits
              have advance := edge70T q off (j+2) (by omega) (more (by omega))
              exact (head.chain (advance.pre tail)).raise (by omega)
        · simp [proposals,fits,nonempty,sized]
          have stop := edge62T q off (k+1) (by
            rw [ge_iff_le,BitVec.le_def,BitVec.toNat_ofNat]; unfold Input.field at sized; omega)
          exact (step.pre (load.pre stop.single)).raise (by omega)
      · simp [proposals,fits,nonempty]
        have stop := edge60T q off (k+1) safe (by
          rw [BitVec.lt_def,BitVec.toNat_ofNat]; unfold Input.field at nonempty; omega)
        exact (step.pre stop.single).raise (by omega)
    · simp [proposals,fits]
      exact (edge59T q off (k+1) (by rw [BitVec.lt_def,remaining,BitVec.toNat_ofNat]; omega)).single.raise (by omega)

theorem body9 (q : Input) (_size : 24 ≤ (q.event 0).toNat)
    (extent : (q.event 0).toNat ≤ q.extent.toNat) (_aligned : (q.event 0).toNat % 8 = 0) :
    Done q .g52 (body q 9) 1100 := by
  by_cases fits : 40 ≤ q.size
  · have safe : 40 ≤ q.extent.toNat := Nat.le_trans fits extent
    refine (edge52F q (by rw [BitVec.lt_def, BitVec.toNat_ofNat]; exact Nat.not_lt.mpr fits)).lead ?_
    by_cases one : 1 ≤ q.field 32
    · refine (edge53F q safe (by rw [BitVec.lt_def, BitVec.toNat_ofNat]; exact Nat.not_lt.mpr one)).lead ?_
      by_cases four : q.field 32 ≤ 4
      · refine (edge55F q (by rw [ge_iff_le,BitVec.le_def,BitVec.toNat_ofNat]; unfold Input.field at four; omega)).lead ?_
        refine (edge56 q).lead ?_
        have checked := names q 40 (q.field 32) one four (by decide) fits extent
        cases valid : proposals q 40 (q.field 32) with
        | false =>
          simp [body,acceptIf,fits,one,four,valid] at checked ⊢
          exact ⟨checked.raise (by omega),by intro h; cases h⟩
        | true =>
          simp [body,acceptIf,fits,one,four,valid] at checked ⊢
          exact ⟨(checked.chain (edge74 q).single).raise (by omega),by intro h; cases h⟩
      · simp [body,acceptIf,fits,one,four]
        exact (edge55T q (by rw [ge_iff_le,BitVec.le_def,BitVec.toNat_ofNat]; unfold Input.field at four; omega)).lead (rejected q _)
    · simp [body,acceptIf,fits,one]
      exact (edge53T q safe (by rw [BitVec.lt_def,BitVec.toNat_ofNat]; exact Nat.lt_of_not_ge one)).lead (rejected q _)
  · simp [body,acceptIf,fits]
    exact (edge52T q (by rw [BitVec.lt_def,BitVec.toNat_ofNat]; exact Nat.lt_of_not_ge fits)).lead (rejected q _)

end Libp2p.CheckEvent
