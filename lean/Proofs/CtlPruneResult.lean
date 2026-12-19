import Proofs.CtlPruneInput

namespace Libp2p.CtlPrune
open Arm64
variable {a : Args} {p : Profile} {i j : Nat} {m t : Memory}

theorem Geometry.cellApart (g : Geometry a) (hi : i < a.q.count) (hj : j < a.q.count)
    (ne : i ≠ j) : disjoint (a.cell i) 64 (a.cell j) 64 := by
  have := g.count
  exact separateOffsets (i:=64*i) (j:=64*j) a.cells (by omega) (by omega) (by omega)

theorem Geometry.topicApart (g : Geometry a) (hi : i < a.q.count) (hj : j < a.q.count)
    (ne : i ≠ j) : disjoint (a.topic i) 456 (a.topic j) 456 := by
  have := g.count
  exact separateOffsets (i:=456*i) (j:=456*j) a.topics (by omega) (by omega) (by omega)

theorem Geometry.cross (g : Geometry a) (hi : i < a.q.count) (hj : j < a.q.count) :
    disjoint (a.cell i) 64 (a.topic j) 456 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  have apart : disjoint a.topics (456*a.q.count) a.cells (64*a.q.count) := h.2.2
  exact (apart.flip.left (i:=64*i) (by omega)).right (i:=456*j) (by omega)

theorem Geometry.reqCell (g : Geometry a) (hi : i < a.q.count) :
    disjoint (a.request+32) 8 (a.cell i) 64 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact (h.2.1.2.left (i:=32) (by decide)).right (i:=64*i) (by omega)

theorem Geometry.reqTopic (g : Geometry a) (hi : i < a.q.count) :
    disjoint (a.request+32) 8 (a.topic i) 456 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact (h.2.1.1.left (i:=32) (by decide)).right (i:=456*i) (by omega)

theorem disjoint.start {a b : Word} {n k : Nat} (h : disjoint a n b k) (lo : 8 ≤ n) :
    disjoint a 8 b k := fun _ hx => h _ (hx.within lo)

theorem gap {i j : Nat} (x : Word) (h : i+8 ≤ j ∨ j+8 ≤ i) (l : i ≤ 48) (r : j ≤ 48) :
    disjoint (x+word i) 8 (x+word j) 8 :=
  separateOffsets x (by omega) (by omega) h

theorem startGap {i : Nat} (x : Word) (lo : 8 ≤ i) (hi : i ≤ 48) :
    disjoint x 8 (x+word i) 8 := by
  have d := gap (i:=0) (j:=i) x (by omega) (by decide) hi
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at d
  exact d

def Staged (p : Profile) (a : Args) (m : Memory) :=
  m.read64 (a.request+32) = a.q.now ∧
  ∀ j, j < a.q.count →
    let r := (reference p a.q).2 j
    m.read64 (a.cell j+40) = r.failure ∧ m.read64 (a.cell j) = r.member ∧
    m.read64 (a.topic j+288) = r.mesh ∧ m.read64 (a.cell j+16) = (a.q.row j).backoff

theorem missed (d : Inputs a m.read64 m.read8) (none : target a.q = Option.none) :
    Output p a m.read64 := by
  intro j hj
  have row := d.records j hj
  simp only [reference,none,reduceCtorEq,if_false,original]
  exact ⟨row.fields.failure,row.fields.member,row.count,d.backoff j hj⟩

theorem noRemoval (d : Inputs a m.read64 m.read8) (found : target a.q = some i)
    (no : ¬joined (a.q.row i)) : Staged p a m := by
  refine ⟨d.header.2.2.2.2.1,?_⟩
  intro j hj
  have row := d.records j hj
  by_cases eq : i = j
  · subst j
    simp only [reference,found,if_true,pruned,no,if_false,original]
    exact ⟨row.fields.failure,row.fields.member,row.count,d.backoff i hj⟩
  · simp only [reference,found,Option.some.injEq,eq,if_false,original]
    exact ⟨row.fields.failure,row.fields.member,row.count,d.backoff j hj⟩

theorem Staged.keep (_g : Geometry a) (h : Staged p a m) (same : Untouched a m t) :
    Staged p a t := by
  have req := same.buffer (p:=a.request) (n:=48) (by simp [Args.buffers])
  refine ⟨(req.part (i:=32) (by decide)).whole.trans h.1,?_⟩
  intro j hj
  obtain ⟨f,b,c,r⟩ := h.2 j hj
  exact ⟨((same.cell hj).part (i:=40) (by decide)).whole.trans f,
    ((same.cell hj).start (by decide)).trans b,((same.topic hj).part (i:=288) (by decide)).whole.trans c,
    ((same.cell hj).part (i:=16) (by decide)).whole.trans r⟩

theorem expectedBackoff (p : Profile) (found : target a.q = some i) (j : Nat) :
    ((reference p a.q).2 j).backoff =
    if i = j ∧ (a.q.row j).backoff < deadline a.q then deadline a.q else (a.q.row j).backoff := by
  by_cases eq : i = j
  · subst i
    by_cases member : joined (a.q.row j) <;>
      simp [reference,found,pruned,member,original]
  · simp [reference,found,eq,original]

theorem Staged.long (h : Staged p a m) (found : target a.q = some i)
    (long : ¬ (a.q.row i).backoff < deadline a.q) : Output p a m.read64 := by
  intro j hj
  obtain ⟨f,b,c,r⟩ := h.2 j hj
  refine ⟨f,b,c,?_⟩
  rw [expectedBackoff p found]
  rw [if_neg (show ¬(i=j ∧ (a.q.row j).backoff < deadline a.q) from
    fun ⟨eq,bad⟩ => long (eq.symm ▸ bad))]
  exact r

theorem Staged.short (g : Geometry a) (h : Staged p a m) (found : target a.q = some i)
    (short : (a.q.row i).backoff < deadline a.q) :
    Output p a (m.write64 (a.cell i+16) (deadline a.q)).read64 := by
  intro j hj
  have hi := targetBound _ found
  obtain ⟨f,b,c,r⟩ := h.2 j hj
  have count := (keepStore m (deadline a.q) (((g.cross hi hj).left (i:=16) (k:=8) (by decide)).right
    (i:=288) (k:=8) (by decide))).whole.trans c
  refine ⟨?_,?_,count,?_⟩
  · refine (keepStore _ _ ?_).whole.trans f
    by_cases eq : i=j
    · subst j; exact gap (i:=16) (j:=40) _ (by decide) (by decide) (by decide)
    · exact ((g.cellApart hi hj eq).left (i:=16) (by decide)).right (i:=40) (by decide)
  · refine (keepStore _ _ ?_).whole.trans b
    by_cases eq : i=j
    · subst j; exact (startGap (i:=16) _ (by decide) (by decide)).flip
    · exact ((g.cellApart hi hj eq).flip.start (by decide)).flip.left (i:=16) (by decide)
  · rw [expectedBackoff p found]
    by_cases eq : i=j
    · subst j; rw [if_pos ⟨rfl,short⟩]; exact RandomBlock.store_load _ _ _
    · rw [if_neg (fun bad => eq bad.1)]
      exact (keepStore _ _ (((g.cellApart hi hj eq).left (i:=16) (by decide)).right
        (i:=16) (by decide))).whole.trans r

end Libp2p.CtlPrune
