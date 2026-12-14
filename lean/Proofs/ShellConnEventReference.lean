import Reference.ShellConnEvent

namespace Libp2p.ShellConnEvent

theorem cursor_eq (q : Request) :
    BitVec.ofNat 64 q.offset + BitVec.ofNat 64 q.count = BitVec.ofNat 64 q.cursor :=
  (BitVec.ofNat_add ..).symm

theorem room_eq {q : Request} (v : Valid q) :
    BitVec.ofNat 64 q.extent - BitVec.ofNat 64 q.cursor = BitVec.ofNat 64 q.room := by
  have h : q.extent = q.room + q.cursor := (Nat.sub_add_cancel v.within).symm
  exact (congrArg (fun n => BitVec.ofNat 64 n - BitVec.ofNat 64 q.cursor) h).trans
    (by rw [BitVec.ofNat_add, BitVec.add_sub_cancel])

theorem room_test {q : Request} (v : Valid q) :
    (BitVec.ofNat 64 q.length).toNat ≤ (BitVec.ofNat 64 q.room).toNat ↔ Fits q := by
  have b : q.room < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) v.sizeFits
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show q.length < 2^64 by unfold Request.length; decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt b]
  rfl

theorem count_eq {q : Request} (ok : Fits q) :
    BitVec.ofNat 64 (newCount q) = BitVec.ofNat 64 q.count + BitVec.ofNat 64 q.length := by
  rw [newCount, if_pos ok, BitVec.ofNat_add]

theorem capacity {q : Request} (v : Valid q) :
    (status q = 0 ↔ Fits q) ∧ (Fits q → q.offset + newCount q ≤ q.extent ∧ newCount q % 8 = 0) := by
  have := v.whole
  have h := v.within
  unfold Request.cursor at h
  by_cases ok : Fits q
  · simp only [status, newCount, ok, if_true, iff_self, true_implies, true_and]
    unfold Fits Request.room Request.cursor Request.length at ok
    unfold Request.length
    omega
  · simp [status, ok]

theorem bounded {q : Request} (v : Valid q) (ok : Fits q) {s p : U64}
    (target : Target s q p) :
    ∃ off : Nat, off + 8 ≤ q.extent ∧ p = s + BitVec.ofNat 64 off := by
  have h := v.header
  unfold Fits Request.length Request.room Request.cursor at ok
  cases target with
  | count => exact ⟨16, by omega, rfl⟩
  | size => exact ⟨q.cursor, by unfold Request.cursor; omega, rfl⟩
  | kind =>
    refine ⟨q.cursor + 8, by unfold Request.cursor; omega, ?_⟩
    rw [dest, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  | handle =>
    refine ⟨q.cursor + 16, by unfold Request.cursor; omega, ?_⟩
    rw [dest, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  | value =>
    refine ⟨q.cursor + 24, by unfold Request.cursor; omega, ?_⟩
    rw [dest, BitVec.ofNat_add, BitVec.add_assoc]
    rfl

theorem append_invariant {M : Type} {put : M → U64 → U64 → M} {s : U64} {q : Request}
    {P : M → Prop} {m : M} (init : P m)
    (step : ∀ m p v, P m → Fits q → Target s q p → P (put m p v)) :
    P (appendRecord put s q m) := by
  unfold appendRecord
  split
  next ok =>
    exact step _ _ _ (step _ _ _ (step _ _ _
      (step _ _ _ (step _ _ _ init ok .count) ok .size) ok .kind) ok .handle) ok .value
  next => exact init

end Libp2p.ShellConnEvent
