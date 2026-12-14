import Proofs.PeerFindRISCV64Serial

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {x y : PeerID} {xs ys : List Entry} {base sp node query : Address}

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


theorem visit_public {e f : Entry} (cursor : Address) (q : SameID x y)
    (tag : e.occupancy = 0#32 ↔ f.occupancy = 0#32)
    (ids : e.occupancy ≠ 0#32 → SameID e.id f.id) :
    visitTrace base sp cursor query x e = visitTrace base sp cursor query y f ∧
      qualifies x e = qualifies y f := by
  by_cases free : e.occupancy = 0#32
  · simp [visitTrace,qualifies,free,tag.mp free]
  have used : f.occupancy ≠ 0#32 := mt tag.mpr free
  have same := ids free
  have d : descriptor e.id x = descriptor f.id y := by
    unfold descriptor idLength
    rw [same.length,q.length]
  constructor
  · simp only [visitTrace,if_neg free,if_neg used,inspectTrace,callTrace,d]
  · have h : (e.occupancy != 0#32) = true := by simpa using free
    have k : (f.occupancy != 0#32) = true := by simpa using used
    simp only [qualifies,h,k,same.compare q]

theorem loop_public (q : SameID x y) (same : SameRecords xs ys) (offset : Nat) :
    loopTrace base sp node query x offset xs = loopTrace base sp node query y offset ys ∧
    (search x offset xs).1 = (search y offset ys).1 := by
  induction xs generalizing ys offset with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,rfl⟩
    | cons => contradiction
  | cons e es ih =>
    cases ys with
    | nil => contradiction
    | cons f fs =>
      obtain ⟨tag,ids,rest⟩ := (show (e.occupancy = 0#32 ↔ f.occupancy = 0#32) ∧
        (e.occupancy ≠ 0#32 → SameID e.id f.id) ∧ SameRecords es fs from same)
      obtain ⟨events,hit⟩ := visit_public (base := base) (sp := sp) (query := query)
        (node + BitVec.ofNat 64 offset) q tag ids
      obtain ⟨later,value⟩ := ih rest (offset + stride)
      cases found : qualifies y f <;>
        simp only [loopTrace,search,events,hit,found,Bool.false_eq_true,ite_true,ite_false,later,value,
          and_self]

theorem publicTrace : PublicTraceClaim := by
  intro l a ra rb x y xs ys s t left right q records
  obtain ⟨u,⟨p,_,_⟩,_,_,_,r⟩ := serial left
  obtain ⟨v,⟨p',_,_⟩,_,_,_,r'⟩ := serial right
  obtain ⟨steps,value⟩ := loop_public (base := l.base) (sp := a.sp) (node := a.node)
    (query := a.query) q records a.table
  rw [search_reference,search_reference] at value
  refine ⟨u,v,_,p.observed,?_,by rw [r,r',value]⟩
  unfold trace
  rw [steps]
  exact p'.observed

#print axioms publicTrace

end Libp2p.PeerFind.RISCV64
