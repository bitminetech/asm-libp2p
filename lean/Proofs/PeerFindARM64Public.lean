import Proofs.PeerFindARM64Serial
import Requirements.PeerFindARM64Policy

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

variable {base : Address} {s u t : State} {extent table : Nat} {id : PeerID} {es : List Entry}

variable {x y : PeerID} {xs ys : List Entry} {sp slot ptr : Address} {a b : List Event}

private theorem prefix_eq (l r : PeerID) :
    equalID l r = (decide (l.length = r.length) &&
      decide ((prefixBytes l).toArray = (prefixBytes r).toArray)) := by
  by_cases eq : l.length = r.length
  · simp only [equalID,dif_pos eq,decide_eq_true eq,Bool.true_and]
    cases l with
    | mk lb lf ln lh =>
      cases r with
      | mk rb rf rn rh =>
        change ln = rn at eq
        subst rn
        simp [prefixBytes,Vector.toArray_inj]
  · simp [equalID,eq]

theorem SameID.compare {l r : PeerID} (hx : SameID x y) (hl : SameID l r) :
    equalID x l = equalID y r := by
  rw [prefix_eq,prefix_eq,hx.bytes,hl.bytes,hx.length,hl.length]

theorem visit_public {e f : Entry} (q : SameID x y)
    (tag : e.occupancy = 0#32 ↔ f.occupancy = 0#32)
    (ids : e.occupancy ≠ 0#32 → SameID e.id f.id)
    (tr : VisitTrace base sp slot ptr x e a)
    (tr' : VisitTrace base sp slot ptr y f b) :
    a = b ∧ qualifies x e = qualifies y f := by
  by_cases free : e.occupancy = 0#32
  · have vacant := tag.mp free
    rw [VisitTrace,if_pos free] at tr
    rw [VisitTrace,if_pos vacant] at tr'
    exact ⟨tr.trans tr'.symm,by simp [qualifies,free,vacant]⟩
  · have occupied := mt tag.mpr free
    have same := (ids free).compare q
    rw [VisitTrace,if_neg free] at tr
    rw [VisitTrace,if_neg occupied] at tr'
    obtain ⟨i,h,rfl⟩ := tr
    obtain ⟨j,k,rfl⟩ := tr'
    rw [(ids free).length,q.length] at h
    have i1 : (e.occupancy != 0#32) = true := by simpa using free
    have i2 : (f.occupancy != 0#32) = true := by simpa using occupied
    exact ⟨by rw [h.unique k,same],by rw [qualifies,qualifies,i1,i2,same]⟩

theorem loop_public (q : SameID x y) (recs : SameRecords xs ys)
    (tr : LoopTrace base sp ptr x slot xs a) (tr' : LoopTrace base sp ptr y slot ys b) :
    a = b := by
  induction xs generalizing slot ys a b with
  | nil =>
    cases ys with
    | nil => exact tr.trans tr'.symm
    | cons => contradiction
  | cons e xs ih =>
    cases ys with
    | nil => contradiction
    | cons f ys =>
      rw [SameRecords] at recs
      rw [LoopTrace] at tr tr'
      obtain ⟨u,hu,rest⟩ := tr
      obtain ⟨v,hv,rest'⟩ := tr'
      obtain ⟨rfl,hit⟩ := visit_public q recs.1 recs.2.1 hu hv
      rw [hit] at rest
      by_cases eq : qualifies y f = true
      · rw [if_pos eq] at rest rest'
        exact rest.trans rest'.symm
      · rw [if_neg eq] at rest rest'
        obtain ⟨r,hr,rfl⟩ := rest
        obtain ⟨w,hw,rfl⟩ := rest'
        rw [ih recs.2.2 hr hw]

theorem trace_public (loc : SamePlacement s t) (q : SameID x y) (recs : SameRecords xs ys)
    (tr : Trace base s table x xs a) (tr' : Trace base t table y ys b) :
    a = b := by
  obtain ⟨u,hu,rfl⟩ := tr
  obtain ⟨v,hv,rfl⟩ := tr'
  have frameEq : frame s = frame t := by rw [frame,frame,loc.stack]
  have slotEq : startSlot s table = startSlot t table := by rw [startSlot,startSlot,loc.statePtr]
  rw [frameEq,slotEq,loc.queryPtr] at hu
  simp only [loop_public q recs hu hv,beginEvents,endEvents,frameEq,loc.statePtr,loc.lengthPtr,
    loc.outputPtr]

#print axioms trace_public
end Libp2p.PeerFind.ARM64
