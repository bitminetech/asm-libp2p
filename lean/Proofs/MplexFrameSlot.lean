import Proofs.MplexFramePreserve
import Proofs.StreamNewWrites

namespace Libp2p.MplexFrame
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

end Libp2p.MplexFrame
