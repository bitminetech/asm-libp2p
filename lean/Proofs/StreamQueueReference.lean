import Requirements.StreamQueue
import Proofs.GSAllocWords

namespace Libp2p.StreamQueue
set_option maxHeartbeats 1600000
variable {q : Request}

theorem countExact (v : Valid q) : (word q.count).toNat = q.count :=
  GSAlloc.exactWord (by rw [←v.count]; exact v.heap.request)

theorem nonzero (v : Valid q) (nz : q.count ≠ 0) : word q.count ≠ 0 := by
  intro e
  exact nz ((countExact v).symm.trans (congrArg BitVec.toNat e))

theorem tailNotNil (v : Valid q) {t} (h : q.tail = some t) : word t ≠ -1 := by
  have := (v.live t h).2.2.1
  have := v.heap.extent
  intro eq
  have he := congrArg BitVec.toNat eq
  rw [GSAlloc.exactWord (by omega)] at he
  change t = 18446744073709551615 at he
  omega

theorem selected (v : Valid q) :
    (q.offset = 0 ∧ (∀ k pos, ¬GSAlloc.Available q.heap k pos) ∧
       GSAlloc.reference q.heap = [(none,0)]) ∨
    (q.offset ≠ 0 ∧ (∃ k pos, GSAlloc.Available q.heap k pos) ∧
       q.offset.toNat + 24 + q.count ≤ q.heap.extent) := by
  rcases GSAlloc.outcome v.heap with ⟨none,eq⟩ | ⟨k,pos,target,avail,_,_,_,_,_,_,eq⟩
  · exact .inl ⟨by simp [Request.offset,eq],none,eq⟩
  have val : q.offset = word (q.heap.start+pos+16) := by
    simp [Request.offset,eq,GSAlloc.edits,GSAlloc.payload]
  obtain ⟨lo,hi,fit,head⟩ := avail
  have lim := (v.heap.free k lo hi pos head).1.2.2.2
  have upper := v.heap.extent
  unfold GSAlloc.Request.extent at upper
  unfold GSAlloc.fits at fit
  rw [v.count] at fit
  have exactOffset : q.offset.toNat = q.heap.start+pos+16 := by
    rw [val,GSAlloc.exactWord (by omega)]
  refine .inr ⟨?_,⟨k,pos,lo,hi,by unfold GSAlloc.fits; rw [v.count]; exact fit,head⟩,?_⟩
  · intro err
    rw [err] at exactOffset
    simp at exactOffset
  · unfold GSAlloc.Request.extent
    omega

theorem correct (v : Valid q) : Correct q := by
  rcases selected v with ⟨zero,none,eq⟩ | ⟨nz,avail,room⟩
  · have no : ¬∃ k pos, GSAlloc.Available q.heap k pos := by
      rintro ⟨k,pos,h⟩; exact none k pos h
    by_cases z : q.count = 0 <;> simp [Correct,Sufficient,status,zero,no,z,eq]
  · change q.offset ≠ 0#64 at nz
    simp [Correct,Sufficient,status,nz,avail,room]

def StateOnly (xs : List GSAlloc.Edit) := ∀ x ∈ xs, x.1 ≠ none

theorem divideState (heap : GSAlloc.Request) (t p n : Nat) :
    StateOnly ((GSAlloc.divide t p n).flatMap (GSAlloc.edits heap)) := by
  induction n with
  | zero => simp [StateOnly,GSAlloc.divide,GSAlloc.edits]
  | succ n ih =>
    simp only [GSAlloc.divide,List.flatMap_cons,GSAlloc.edits]
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · simp at h
      rcases h with rfl | rfl | rfl | rfl <;> simp
    exact ih x h

theorem editsShape (v : Valid q) : ∃ xs, GSAlloc.reference q.heap = (none,q.offset)::xs ∧ StateOnly xs := by
  rcases GSAlloc.outcome v.heap with ⟨_,eq⟩ | ⟨k,pos,t,_,_,_,_,_,_,_,eq⟩
  · exact ⟨[],by simp [eq,Request.offset],by simp [StateOnly]⟩
  have ih := divideState q.heap t pos (k-t)
  generalize (GSAlloc.divide t pos (k-t)).flatMap (GSAlloc.edits q.heap) = xs at eq ih
  cases next : q.heap.next pos with
  | none =>
    simp [eq,Request.offset,GSAlloc.edits,next]
    intro z hz
    simp only [List.mem_cons] at hz
    repeat' first | exact ih z hz | (rcases hz with rfl | hz; exact by simp)
  | some x =>
    simp [eq,Request.offset,GSAlloc.edits,next]
    intro z hz
    simp only [List.mem_cons] at hz
    repeat' first | exact ih z hz | (rcases hz with rfl | hz; exact by simp)

end Libp2p.StreamQueue
