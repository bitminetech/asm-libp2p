import Proofs.StreamNewReference
import Proofs.StreamAbortReference
import Requirements.QOpened
import Proofs.HeapAllocWords

namespace Libp2p.QOpened
variable {q : Request}

theorem localSlotRead (f : Nat → Word)
    (h : ∀ i, i < q.streams.count → f (q.streams.start+i*368) = q.headers (q.streams.start+i*368)) :
    word (Stream.lookup q.streams f q.tag) = localSlot q := by
  simp only [localSlot,Stream.lookup,Stream.stride]
  split
  · rw [h _ ‹_›]
  · rfl

theorem localSlotRange (v : Valid q) (nz : localSlot q ≠ 0) :
    (localSlot q).toNat % 8 = 0 ∧ (localSlot q).toNat + 368 ≤ q.extent := by
  have a := v.streams.aligned
  have b := v.streams.inState
  have c := v.streams.extentFits
  unfold Stream.stride at b
  simp only [localSlot,Stream.lookup,Stream.stride] at nz ⊢
  split <;> simp_all only [↓reduceIte] <;> try contradiction
  split <;> simp_all only [↓reduceIte] <;> try contradiction
  simp only [word,BitVec.toNat_ofNat]
  omega

theorem ownerRange (v : Valid q) (nz : localSlot q ≠ 0) :
    (ownerOffset q).toNat % 8 = 0 ∧ (ownerOffset q).toNat + 1680 ≤ q.extent := by
  have a := q.lookup.layout.connections.aligned
  have b := q.lookup.layout.connections.inState
  have c := v.streams.extentFits
  have d := v.owner nz
  unfold Conn.stride at b
  unfold Request.extent at *
  simp only [ownerOffset,word,BitVec.toNat_ofNat]
  omega

theorem inboundRange (v : Valid q) (nz : inbound q ≠ 0) :
    (inbound q).toNat % 8 = 0 ∧ (inbound q).toNat + 1680 ≤ q.extent := by
  have a := q.lookup.offset_aligned
  have c := v.streams.extentFits
  have b := q.lookup.result_range
  unfold Conn.stride at b
  unfold Request.extent at *
  rcases b with b | ⟨_,b⟩
  · exact False.elim (nz (by rw [inbound,b]; rfl))
  simp only [inbound,QConnOf.Lookup.result] at nz b ⊢
  split <;> simp_all only [true_and,↓reduceIte] <;> try contradiction
  simp only [word,BitVec.toNat_ofNat]
  omega

theorem wireNeeded (q : Request) (h : binds q ∨ rejects q) : q.wire ≠ 0 := by
  intro z
  simp only [binds,rejects,decision,unwanted,z,↓reduceIte] at h
  split at h <;> repeat' first | split at h | contradiction | simp_all

theorem correct (v : Valid q) : Correct q := by
  refine ⟨fun a => StreamNew.outcome (v.create a),fun a => StreamAbort.outcome (v.abort a),?_,?_⟩
  · intro a
    exact ⟨wireNeeded q (.inl a),(v.binding a).2.2.1,(v.binding a).2.1⟩
  · intro a
    refine ⟨wireNeeded q (.inr a),?_⟩
    simp only [QReset.reference]
    split <;> simp_all

end Libp2p.QOpened
