import Requirements.StreamKill
import Proofs.StreamResetFields

namespace Libp2p.StreamKill

theorem roomValue {q : Request} (v : Valid q) :
    (room q).toNat = q.failure.extent - (q.failure.offset + q.failure.count) := by
  have bound : q.failure.offset + q.failure.count ≤ q.failure.extent := v.actions.within
  have hi : q.failure.extent < 2^64 := v.actions.sizeFits
  have h : word (q.failure.extent - (q.failure.offset + q.failure.count)) + cursor q = extent q := by
    unfold extent cursor offset count word
    rw [← BitVec.ofNat_add,← BitVec.ofNat_add,Nat.sub_add_cancel bound]
  unfold room
  rw [← h,BitVec.add_sub_cancel,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem outcome {q : Request} (v : Valid q) : Outcome q := by
  have h24 : room q < 24 ↔ q.failure.extent - (q.failure.offset + q.failure.count) < 24 := by
    rw [BitVec.lt_def,roomValue v]; rfl
  have h32 : room q < 32 ↔ q.failure.extent - (q.failure.offset + q.failure.count) < 32 := by
    rw [BitVec.lt_def,roomValue v]; rfl
  refine ⟨StreamReset.outcome v.free.reset,?_⟩
  unfold delivery notice
  grind

end Libp2p.StreamKill
