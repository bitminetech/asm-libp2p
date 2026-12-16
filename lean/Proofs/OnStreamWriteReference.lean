import Requirements.OnStreamWrite
import Proofs.StreamQueueReference
import Proofs.OnStreamCloseReference
import Proofs.StreamAbortReference

namespace Libp2p.OnStreamWrite
variable {q : Request}

theorem below (v : Valid q) (a : Active q) : ¬limit q < total q ↔ Fits q := by
  unfold limit total pending count word Fits
  rw [BitVec.lt_def,← BitVec.ofNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt v.cap,Nat.mod_eq_of_lt (v.sum a)]
  exact Nat.not_lt

theorem outcome (v : Valid q) : Outcome q := by
  have row := OnStreamClose.outcome v.row
  have notice (r : Reject q) : StreamAbort.notice q.abort = .reset := by
    have hit : OnStreamClose.hit q.row := by
      by_cases hit : OnStreamClose.hit q.row
      · exact hit
      · exact False.elim (r.1.1 (row.1.trans (if_neg hit)))
    have bit := (OnStreamClose.testedReport _).2 hit.2.2.2.2
    have eq : flags q = OnStreamClose.flags q.row := by
      unfold flags selected
      rw [row.1,if_pos hit]
      rfl
    erw [StreamAbort.notice, v.kind r, if_pos rfl, StreamAbort.flags, v.original r, eq, if_neg bit]
  have ok : Active q → Fits q → (StreamQueue.status q.queue = 0 ↔ StreamQueue.Sufficient q.queue) :=
    fun a f => (StreamQueue.correct (v.queue a f)).1
  have cap := below v
  refine ⟨row,?_,?_,?_,?_,fun r => ⟨StreamAbort.outcome (v.abort r),v.handle r,v.reason r,notice r⟩⟩
  all_goals
    unfold route
    unfold Active at *
    grind

end Libp2p.OnStreamWrite
