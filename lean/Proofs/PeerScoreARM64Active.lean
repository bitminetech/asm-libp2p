import Proofs.PeerScoreARM64TestMesh
import Proofs.PeerScoreARM64JoinedBranch
import Proofs.PeerScoreARM64DoQuantum
import Proofs.PeerScoreARM64DoTime
import Proofs.PeerScoreARM64ActiveBranch
import Proofs.PeerScoreARM64DeficitBranch
import Proofs.PeerScoreARM64DoDeficit
import Proofs.PeerScoreARM64DoFirst
import Proofs.PeerScoreARM64DoFailure
import Proofs.PeerScoreARM64DoInvalid
import Proofs.PeerScoreARM64DoSum
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def meshEvents (c : Call) (i : Nat) :=
  testMeshEvents c i ++ joinedBranchEvents c i ++
    if (c.a.q.topic i).membership &&& 2 = 0 then [] else
      doQuantumEvents c i ++ doTimeEvents c i ++ activeBranchEvents c i ++
        if (c.a.q.topic i).activation < age c.a.q (c.a.q.topic i) then
          deficitBranchEvents c i ++
            if Binary64.less .arm64 (c.a.q.topic i).deliveries (c.a.q.topic i).threshold then
              doDeficitEvents c i else []
        else []

private def adjust (q : Request) (k : Topic) (initial : Word) :=
  if k.activation < age q k ∧ Binary64.less .arm64 k.deliveries k.threshold = true then
    Binary64.weighted .arm64 initial
      (Binary64.square .arm64 (Binary64.sub .arm64 k.threshold k.deliveries)) k.meshWeight
  else initial

private theorem selected (q : Request) (k : Topic) :
    mesh .arm64 q k =
      if k.membership &&& 2 = 0 then 0 else adjust q k (timeInMesh .arm64 q k) := rfl

private theorem offValue (q : Request) (k : Topic) (off : k.membership &&& 2 = 0) :
    mesh .arm64 q k = 0 := (selected q k).trans (if_pos off)

private theorem normalValue (q : Request) (k : Topic) (onMesh : k.membership &&& 2 ≠ 0)
    (skip : ¬ (k.activation < age q k ∧ Binary64.less .arm64 k.deliveries k.threshold = true)) :
    mesh .arm64 q k = timeInMesh .arm64 q k := by
  rw [selected,if_neg onMesh,adjust,if_neg skip]

private theorem chargeValue (q : Request) (k : Topic) (onMesh : k.membership &&& 2 ≠ 0)
    (old : k.activation < age q k) (below : Binary64.less .arm64 k.deliveries k.threshold = true) :
    mesh .arm64 q k = Binary64.weighted .arm64 (timeInMesh .arm64 q k)
      (Binary64.square .arm64 (Binary64.sub .arm64 k.threshold k.deliveries)) k.meshWeight := by
  rw [selected,if_neg onMesh,adjust,if_pos (And.intro old below)]

theorem meshValue (e : Boundary c s) (h : At c s t (c.base+204)) {i : Nat}
    (hi : i < c.a.q.topicCount) (cur : Active c t i) (total : t.readVReg64 16 = x) :
    ∃ u, Segment c.base t (meshEvents c i) u ∧ At c s u (c.base+316) ∧
      Active c u i ∧ u.readVReg64 16 = x ∧ u.readVReg64 17 = mesh .arm64 c.a.q (c.a.q.topic i) := by
  obtain ⟨_,r1,h1,_,c1,f1,x1,y1⟩ := testMesh e h hi cur total
  obtain ⟨u2,r2,h2,_,c2,x2,y2⟩ := joinedBranch e h1 hi c1 x1 y1 f1
  change At c s u2 (if (c.a.q.topic i).membership &&& 2 = 0 then c.base+316 else c.base+220) at h2
  unfold meshEvents
  by_cases j : (c.a.q.topic i).membership &&& 2 = 0
  · rw [if_pos j] at h2
    rw [if_pos j,List.append_nil]
    exact ⟨u2,r1.append r2,h2,c2,x2,y2.trans (offValue _ _ j).symm⟩
  rw [if_neg j] at h2
  rw [if_neg j]
  obtain ⟨_,r3,h3,_,c3,x3,y3,a,q⟩ := doQuantum e h2 hi c2 x2 y2
  obtain ⟨_,r4,h4,_,c4,x4,y4,d⟩ := doTime e h3 hi c3 x3 y3 q a
  obtain ⟨u5,r5,h5,_,c5,x5,y5⟩ := activeBranch e h4 hi c4 x4 y4 d
  have prefixRun := (r1.append r2).append ((r3.append r4).append r5)
  by_cases old : (c.a.q.topic i).activation < age c.a.q (c.a.q.topic i)
  · rw [if_pos old] at h5
    simp only [old,if_true,true_and]
    obtain ⟨u6,r6,h6,_,c6,x6,y6,b,f⟩ := deficitBranch e h5 hi c5 x5 y5
    by_cases below : Binary64.less .arm64 (c.a.q.topic i).deliveries (c.a.q.topic i).threshold = true
    · rw [if_pos below] at h6
      obtain ⟨u7,r7,h7,_,c7,x7,y7⟩ := doDeficit e h6 hi c6 x6 y6 f b
      simp only [below,if_true]
      exact ⟨u7,by rw [← List.append_assoc];exact prefixRun.append (r6.append r7),h7,c7,x7,y7.trans (chargeValue _ _ j old below).symm⟩
    rw [if_neg below] at h6
    simp only [below,if_false,List.append_nil]
    exact ⟨u6,by rw [← List.append_assoc];exact prefixRun.append r6,h6,c6,x6,y6.trans (normalValue _ _ j (fun h => below h.2)).symm⟩
  rw [if_neg old] at h5
  simp only [old,false_and,if_false,List.append_nil]
  exact ⟨u5,prefixRun,h5,c5,x5,y5.trans (normalValue _ _ j (fun h => old h.1)).symm⟩

def activeEvents (c : Call) (i : Nat) :=
  meshEvents c i ++ doFirstEvents c i ++ doFailureEvents c i ++ doInvalidEvents c i ++ doSumEvents c i

theorem scoreActive (e : Boundary c s) (h : At c s t (c.base+204)) {i : Nat}
    (hi : i < c.a.q.topicCount) (cur : Active c t i) (total : t.readVReg64 16 = x) :
    ∃ u, Segment c.base t (activeEvents c i) u ∧ At c s u (c.base+380) ∧
      Cursor c u i ∧ u.readVReg64 16 =
        Binary64.weighted .arm64 x (contribution .arm64 c.a.q (c.a.q.topic i)) (c.a.q.topic i).weight := by
  obtain ⟨_,r1,h1,c1,x1,y1⟩ := meshValue e h hi cur total
  obtain ⟨_,r2,h2,_,c2,x2,y2⟩ := doFirst e h1 hi c1 x1 y1
  obtain ⟨_,r3,h3,_,c3,x3,y3⟩ := doFailure e h2 hi c2 x2 y2
  obtain ⟨_,r4,h4,_,c4,x4,y4⟩ := doInvalid e h3 hi c3 x3 y3
  obtain ⟨u,r5,h5,_,c5,x5⟩ := doSum e h4 hi c4 x4 y4
  exact ⟨u,(((r1.append r2).append r3).append r4).append r5,h5,c5.toCursor,x5⟩

end Libp2p.PeerScore.ARM64
