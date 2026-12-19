import Proofs.CtlPruneResult
namespace Libp2p.CtlPrune
open Arm64
variable {a : Args} {p : Profile} {i j : Nat} {m t : Memory} {x y : Word} {n : Nat}

theorem scoringKept (p : Profile) (q : ScoreMeshLeave.Request) (m : Memory)
    (h : disjoint (x+40) 8 y n) :
    Unchanged m (ScoreMeshLeave.applyUpdate p q Memory.write64 x m) y n := by
  unfold ScoreMeshLeave.applyUpdate
  split
  · exact keepStore _ _ h
  · exact .refl _ _ _

theorem scoringValue (p : Profile) (q : ScoreMeshLeave.Request) (m : Memory)
    (orig : m.read64 (x+40) = q.failure) :
    (ScoreMeshLeave.applyUpdate p q Memory.write64 x m).read64 (x+40) =
      (ScoreMeshLeave.reference p q).2 := by
  unfold ScoreMeshLeave.applyUpdate
  split
  · exact RandomBlock.store_load _ _ _
  · rename_i no
    simpa only [ScoreMeshLeave.reference,if_neg no] using orig

theorem removalKept (p : Profile) (m : Memory) (a : Args) (i : Nat)
    (cell : disjoint (a.cell i) 64 x n) (topic : disjoint (a.topic i) 456 x n) :
    Unchanged m (MeshRemove.update p (a.q.row i).mesh Memory.write64 (a.cell i) (a.topic i) m) x n := by
  unfold MeshRemove.update
  exact ((scoringKept _ _ _ (cell.left (i:=40) (by decide))).trans
    (keepStore _ _ (cell.start (by decide)))).trans (keepStore _ _ (topic.left (i:=288) (by decide)))

theorem removal (g : Geometry a) (d : Inputs a m.read64 m.read8) (found : target a.q = some i)
    (member : joined (a.q.row i)) (p : Profile) :
    Staged p a (MeshRemove.update p (a.q.row i).mesh Memory.write64 (a.cell i) (a.topic i) m) := by
  have hi := targetBound _ found
  refine ⟨(removalKept _ _ _ _ (g.reqCell hi).flip (g.reqTopic hi).flip).whole.trans d.header.2.2.2.2.1,?_⟩
  intro j hj
  obtain ⟨row,count⟩ := d.records j hj
  by_cases eq : i = j
  · subst j
    have off := ((g.cross hi hi).flip.left (i:=288) (k:=8) (by decide))
    simp only [reference,found,if_true,pruned,member,MeshRemove.update,MeshRemove.reference]
    refine ⟨?_,?_,RandomBlock.store_load _ _ _,?_⟩
    · refine (keepStore _ _ (off.right (i:=40) (by decide))).whole.trans ?_
      refine (keepStore _ _ (startGap (i:=40) _ (by decide) (by decide))).whole.trans ?_
      exact scoringValue _ _ _ row.failure
    · exact (keepStore _ _ (off.flip.start (by decide)).flip).whole.trans (RandomBlock.store_load _ _ _)
    · refine (keepStore _ _ (off.right (i:=16) (by decide))).whole.trans ?_
      refine (keepStore _ _ (startGap (i:=16) _ (by decide) (by decide))).whole.trans ?_
      exact (scoringKept _ _ _ (gap (i:=40) (j:=16) _ (by decide) (by decide) (by decide))).whole.trans
        (d.backoff i hj)
  · have col := removalKept p m a i (g.cellApart hi hj eq) (g.cross hj hi).flip
    have top := removalKept p m a i (g.cross hi hj) (g.topicApart hi hj eq)
    simp only [reference,found,Option.some.injEq,eq,if_false,original]
    exact ⟨(col.part (i:=40) (by decide)).whole.trans row.failure,
      (col.start (by decide)).trans row.member,(top.part (i:=288) (by decide)).whole.trans count,
      (col.part (i:=16) (by decide)).whole.trans (d.backoff j hj)⟩

end Libp2p.CtlPrune
