import Proofs.YamuxFramePreserve
import Proofs.StreamNewWrites

namespace Libp2p.YamuxFrame
open Arm64

set_option maxHeartbeats 3000000

theorem createdSlot {M : Type} (projectMem : M → Memory) (store : M → Word → Word → M)
    (hom : ∀ m p v, projectMem (store m p v) = (projectMem m).write64 p v)
    (q : StreamNew.Request) (valid : StreamNew.Valid q) (p out : Word)
    (sep : disjoint p q.extent out 8) (m : M) :
    (projectMem (StreamNew.reference store p out q m)).read64 out = StreamNew.slot q := by
  have first : (projectMem (AllocSlot.reference store p out q.table m)).read64 out = StreamNew.slot q := by
    unfold AllocSlot.reference StreamNew.slot StreamNew.selection
    cases AllocSlot.vacancy q.table (word q.table.offset) q.table.heads with
    | none => exact (congrArg (fun u => Memory.read64 u out) (hom _ _ _)).trans (RandomBlock.store_load _ _ _)
    | some pair =>
      obtain ⟨a,b⟩ := pair
      exact (congrArg (fun u => Memory.read64 u out) (hom _ _ _)).trans (RandomBlock.store_load _ _ _)
  have keep (m : M) (v a : Word) (i : Nat) (fit : a.toNat+i+8 ≤ q.extent) :
      (projectMem (store m (p+a+word i) v)).read64 out = (projectMem m).read64 out := by
    rw [hom, show p+a+word i = p+word (a.toNat+i) by simp [word,BitVec.ofNat_add,BitVec.add_assoc]]
    exact (keepStore _ _ (sep.left fit)).whole
  unfold StreamNew.reference
  dsimp only
  split
  · exact first
  next nz =>
    have row := (StreamNew.range valid nz).2
    have own := (StreamNew.ownerRange valid).2
    have top := valid.storage
    have populate (m : M) :
        (projectMem (StreamNew.populate store p q m)).read64 out = (projectMem m).read64 out := by
      unfold StreamNew.populate
      dsimp only
      erw [keep _ _ (StreamNew.slot q) 112 (by omega),
           keep _ _ (StreamNew.slot q) 120 (by omega),
           keep _ _ (StreamNew.slot q) 96 (by omega),
           keep _ _ (StreamNew.slot q) 88 (by omega),
           keep _ _ (StreamNew.slot q) 72 (by omega),
           keep _ _ (StreamNew.slot q) 64 (by omega),
           keep _ _ (StreamNew.slot q) 56 (by omega),
           keep _ _ (StreamNew.slot q) 24 (by omega),
           keep _ _ (StreamNew.slot q) 16 (by omega),
           keep _ _ (StreamNew.slot q) 8 (by omega)]
    unfold StreamNew.link
    dsimp only
    split
    · erw [keep _ _ (StreamNew.conn q) 1528 (by omega),keep _ _ (StreamNew.conn q) 1520 (by omega),
        populate,first]
    next prev =>
      have linked := (StreamNew.previousRange valid prev).2
      erw [keep _ _ (StreamNew.previous q) 120 (by omega),keep _ _ (StreamNew.conn q) 1528 (by omega),
        keep _ _ (StreamNew.conn q) 1520 (by omega),populate,first]


theorem selectedSlot {M : Type} (v : M → Memory) (store : M → Word → Word → M)
    (short : M → Word → BitVec 32 → M)
    (hom : ∀ m p w, v (store m p w) = (v m).write64 p w)
    (outside : ∀ m p w x, ¬covers p 4 x → (v (short m p w)).read8 x = (v m).read8 x)
    (q : YamuxStream.Request) (valid : YamuxStream.Valid q) (p out : Word)
    (sep : disjoint p q.stream.extent out 8) (m : M) :
    (v (YamuxStream.reference store short p out q m)).read64 out = YamuxStream.answer q := by
  have own := (StreamNew.ownerRange valid.stream).2
  have top := valid.stream.storage
  have direct (m : M) (w : Word) : (v (store m out w)).read64 out = w := by
    rw [hom,RandomBlock.store_load]
  have keep (m : M) (w a : Word) (i : Nat) (fit : a.toNat+i+8 ≤ q.stream.extent) :
      (v (store m (p+a+word i) w)).read64 out = (v m).read64 out := by
    rw [hom, show p+a+word i = p+word (a.toNat+i) by simp [word,BitVec.ofNat_add,BitVec.add_assoc]]
    exact (keepStore _ _ (sep.left fit)).whole
  unfold YamuxStream.reference YamuxStream.answer
  cases h : YamuxStream.decideFrame q with
  | existing off => exact direct _ _
  | protocolError => exact direct _ _
  | reset =>
    dsimp only [YamuxStream.enqueue,YamuxStream.conn]
    split
    · rename_i room
      have n := MuxRst.count_lt_capacity room
      unfold MuxRst.capacity at n
      have fit : (StreamNew.conn q.stream).toNat+1632+MuxRst.slotOffset q.resets+4 ≤ q.stream.extent := by
        unfold MuxRst.slotOffset
        omega
      erw [keep _ _ (StreamNew.conn q.stream) 1632 (by omega)]
      refine Eq.trans ?_ (direct m 0)
      apply Unchanged.whole
      intro x hx
      apply outside
      rw [show p+StreamNew.conn q.stream+1632+word (MuxRst.slotOffset q.resets) =
          p+word ((StreamNew.conn q.stream).toNat+1632+MuxRst.slotOffset q.resets) by
            simp [word,BitVec.ofNat_add,BitVec.add_assoc]]
      exact (sep.left fit).flip _ hx
    · exact direct _ _
  | opened off =>
    have ok : off = StreamNew.slot q.stream ∧ off ≠ 0 := by
      unfold YamuxStream.decideFrame at h
      split at h
      · split at h
        · contradiction
        split at h
        · contradiction
        next h0 =>
          cases h
          exact ⟨rfl,fun eq => h0 (by simp [eq])⟩
      · contradiction
    obtain ⟨rfl,nz⟩ := ok
    have fit := (StreamNew.range valid.stream nz).2
    dsimp only [YamuxStream.conn]
    erw [keep _ _ (StreamNew.conn q.stream) 1536 (by omega), keep _ _ (StreamNew.slot q.stream) 24 (by omega)]
    exact createdSlot v store hom _ valid.stream p out sep m

end Libp2p.YamuxFrame
