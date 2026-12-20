import Proofs.RpcSubRow
import Models.RpcSubDeparture

namespace Libp2p.RpcSub
open Arm64
set_option maxHeartbeats 4000000
variable {a : Args} {m t u : Memory} {i : Nat} {p : MeshRemove.Profile}

theorem Ready.fields (g : Geometry a) (hi : i < a.q.entries.length) (h : Ready a m t)
    (d : Inputs a m.read64 m.read8) :
    MeshRemove.Inputs t.read64 (a.sub i) (a.topic i) a.now (a.state+920) (a.q.membership i) := by
  have r := g.layout hi
  have s := Ready.node g h
  have sep := g.separate
  simp only [Args.buffers,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq] at sep
  have now : Unchanged m t a.now 8 :=
    fun x hx => h _ (Args.data_of (p:=a.now) (n:=8) (by simp [Args.buffers]) hx)
      (fun ha => sep.2.2.1 _ ha hx)
  have b := d.membership i hi
  have f := b.fields
  have cell (j : Nat) (fit : j+8 ≤ 64) :
      t.read64 (a.sub i+word j) = m.read64 (a.sub i+word j) :=
    Unchanged.whole (fun _ hx => s _ (r.cell _ (hx.slice fit)))
  exact ⟨⟨(s.part (i:=920) (k:=8) (by have := g.header;omega)).whole.trans f.scoringValue,
    (Unchanged.whole (fun _ hx => s _ (r.topic _ (hx.within (by decide))))).trans f.used,
    (r.read s 8 (by decide)).trans f.flags,r.memberAt s d hi,now.whole.trans f.now,
    (cell 8 (by decide)).trans f.graft,(r.read s 408 (by decide)).trans f.activation,
    (cell 32 (by decide)).trans f.deliveries,(r.read s 392 (by decide)).trans f.threshold,
    (cell 40 (by decide)).trans f.failure⟩,(r.read s 288 (by decide)).trans b.count⟩

def leftMesh (p : MeshRemove.Profile) (a : Args) (i : Nat) (m : Memory) :=
  if offMesh a.q i then m else
    MeshRemove.update p (a.q.membership i) Memory.write64 (a.sub i) (a.topic i) m

def detached (a : Args) (i : Nat) (m : Memory) :=
  ((m.write64 (a.topic i+296) (afterFanout a.q i)).write64 (a.sub i)
    (afterFlags a.q i &&& (-32))).write64 (a.topic i+312) (a.q.subscribers i-1)

def tidied (a : Args) (i : Nat) (m : Memory) :=
  if unused a.q i then (detached a i m).write64 (a.topic i) 0 else detached a i m

theorem leaveResult (p : MeshRemove.Profile) (a : Args) (i : Nat) (m : Memory) :
    leave p Memory.write64 (a.sub i) (a.topic i) a.q i m = tidied a i (leftMesh p a i m) := by
  unfold leave tidied unused detached leftMesh afterFanout afterMesh afterFlags offMesh
  split <;> rfl

structure Leaving (a : Args) (i : Nat) (t : Memory) : Prop where
  memberAt : t.read64 (a.sub i) = afterFlags a.q i
  flags : t.read64 (a.topic i+8) = (a.q.membership i).departure.flags
  mesh : t.read64 (a.topic i+288) = afterMesh a.q i
  fanout : t.read64 (a.topic i+296) = a.q.fanout i
  peers : t.read64 (a.topic i+312) = a.q.subscribers i

theorem Row.skipCell (r : Row a i) (m : Memory) (v : Word) (j : Nat) (hj : j+8 ≤ 456) :
    (m.write64 (a.sub i) v).read64 (a.topic i+word j) = m.read64 (a.topic i+word j) :=
  Unchanged.whole (fun x hx => Except.store _ _ _ _ (fun hc => r.apart _ (hc.within (by decide)) (hx.slice hj)))

theorem Row.memberWrite (r : Row a i) (m : Memory) (v w : Word) :
    ((m.write64 (a.sub i) v).write64 (a.topic i+288) w).read64 (a.sub i) = v := by
  refine Eq.trans (Unchanged.whole (fun x hx => Except.store _ _ _ _ (fun hc =>
    r.apart _ (hx.within (by decide)) (covers.slice (i:=288) hc (by decide))))) ?_
  exact RandomBlock.store_load _ _ _

theorem Row.removalAway (r : Row a i) (t : Memory) (p : MeshRemove.Profile)
    (j : Nat) (hj : j+8 ≤ 456) (ne : j+8 ≤ 288 ∨ 296 ≤ j) :
    (MeshRemove.update p (a.q.membership i) Memory.write64 (a.sub i) (a.topic i) t).read64
      (a.topic i+word j) = t.read64 (a.topic i+word j) := by
  unfold MeshRemove.update
  dsimp only
  refine (readSlot _ _ 288 j _ (by decide) (by omega) (by omega)).trans ?_
  refine (r.skipCell _ _ j hj).trans ?_
  unfold ScoreMeshLeave.applyUpdate
  split
  · exact (keepStore _ _ ((r.apart.left (i:=40) (k:=8) (by decide)).right hj)).whole
  rfl

theorem leaving (g : Geometry a) (hi : i < a.q.entries.length) (h : Ready a m t)
    (d : Inputs a m.read64 m.read8) (same : Untouched a (leftMesh p a i t) u) : Leaving a i u := by
  have r := g.layout hi
  have s := Ready.node g h
  have s := Ready.node g h
  have before := Ready.fields g hi h d
  have fanout := (r.read s 296 (by decide)).trans (d.fanout _ hi)
  have peers := (r.read s 312 (by decide)).trans (d.subscribers _ hi)
  refine ⟨(same.wordAt r.editCell.read).trans ?_,(same.wordAt (r.edit 8 (by decide)).read).trans ?_,
    (same.wordAt (r.edit 288 (by decide)).read).trans ?_,(same.wordAt (r.edit 296 (by decide)).read).trans ?_,
    (same.wordAt (r.edit 312 (by decide)).read).trans ?_⟩
  · unfold leftMesh afterFlags
    split
    · exact before.fields.member
    exact r.memberWrite _ _ _
  · unfold leftMesh
    split
    · exact before.fields.flags
    exact (r.removalAway t p 8 (by decide) (.inl (by decide))).trans before.fields.flags
  · unfold leftMesh afterMesh
    split
    · exact before.count
    exact RandomBlock.store_load _ _ _
  · unfold leftMesh
    split
    · exact fanout
    exact (r.removalAway t p 296 (by decide) (.inr (by decide))).trans fanout
  · unfold leftMesh
    split
    · exact peers
    exact (r.removalAway t p 312 (by decide) (.inr (by decide))).trans peers

theorem Untouched.tidy (h : Untouched a m t) (i : Nat) :
    Untouched a (tidied a i m) (tidied a i t) := by
  have same : Untouched a (detached a i m) (detached a i t) := ((h.store _ _).store _ _).store _ _
  unfold tidied
  split
  · exact same.store _ _
  exact same

end Libp2p.RpcSub
