import Proofs.PeerFindX86_64Serial
import Requirements.PeerFindX86_64Equal

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

variable {x y : PeerID} {xs ys : List Entry} {base sp row query : Val}
  {a b : List Observation}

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


theorem attempt_public {e f : Entry} (q : SameID x y)
    (tag : e.occupancy = 0#32 ↔ f.occupancy = 0#32)
    (ids : e.occupancy ≠ 0#32 → SameID e.id f.id)
    (first : Attempt base sp row query x e a) (second : Attempt base sp row query y f b) :
    a = b ∧ qualifies x e = qualifies y f := by
  unfold Attempt at first second
  by_cases free : e.occupancy = 0#32
  · rw [if_pos free] at first
    rw [if_pos (tag.mp free)] at second
    exact ⟨first.trans second.symm,by simp [qualifies,free,tag.mp free]⟩
  have used : f.occupancy ≠ 0#32 := mt tag.mpr free
  have same := ids free
  rw [if_neg free] at first
  rw [if_neg used] at second
  obtain ⟨u,h,rfl⟩ := first
  obtain ⟨v,k,rfl⟩ := second
  rw [same.length,q.length] at h
  rw [h.unique k]
  simp only [qualifies,bne_iff_ne.mpr free,bne_iff_ne.mpr used,same.compare q,and_self]

theorem loop_public (q : SameID x y) (same : SameRecords xs ys)
    (first : LoopTrace base sp query x row xs a)
    (second : LoopTrace base sp query y row ys b) (offset : Nat) :
    a = b ∧ (search x offset xs).1 = (search y offset ys).1 := by
  induction xs generalizing ys row offset a b with
  | nil =>
    cases ys with
    | nil => exact ⟨first.trans second.symm,rfl⟩
    | cons => contradiction
  | cons e es ih =>
    cases ys with
    | nil => contradiction
    | cons f fs =>
      rw [SameRecords] at same
      rw [LoopTrace] at first second
      obtain ⟨u,h,rest⟩ := first
      obtain ⟨v,k,last⟩ := second
      obtain ⟨events,hit⟩ := attempt_public q same.1 same.2.1 h k
      rw [hit,events] at rest
      by_cases found : qualifies y f = true
      · rw [if_pos found] at rest last
        exact ⟨rest.trans last.symm,by simp [search,hit,found]⟩
      · rw [if_neg found] at rest last
        obtain ⟨as,ha,rfl⟩ := rest
        obtain ⟨bs,hb,rfl⟩ := last
        obtain ⟨later,value⟩ := ih same.2.2 ha hb (offset + stride)
        exact ⟨by rw [later],by simp only [search,hit,if_neg found,value]⟩

theorem publicTrace : PublicTraceClaim := by
  intro base s t extent table x y xs ys left right loc q records
  obtain ⟨u,_,run,⟨body,h,rfl⟩,result,_,_⟩ := serial left
  obtain ⟨v,_,other,⟨tail,k,rfl⟩,out,_,_⟩ := serial right
  have stack : frame s = frame t := by rw [frame,frame,loc.stack]
  have start : startSlot s table = startSlot t table := by rw [startSlot,startSlot,loc.node]
  rw [stack,loc.query,start] at h
  obtain ⟨steps,value⟩ := loop_public q records h k table
  rw [search_reference,search_reference] at value
  refine ⟨u,v,_,run,?_,by rw [result.2,out.2,value]⟩
  rw [steps,stack,loc.size,loc.output,loc.stack,loc.node]
  exact other

#print axioms publicTrace

end Libp2p.PeerFind.X86_64
