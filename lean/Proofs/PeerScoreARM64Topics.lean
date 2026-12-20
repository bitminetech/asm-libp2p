import Proofs.PeerScoreARM64Active
import Proofs.PeerScoreARM64Lookup
import Proofs.PeerScoreARM64GetCell
import Proofs.PeerScoreARM64LoopCheck
import Proofs.PeerScoreARM64Advance
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def bodyEvents (c : Call) (i : Nat) :=
  lookupEvents c i ++ if configured c i then getCellEvents c i ++
    (activeEvents c i).map Event.localStep else []

theorem body (e : Boundary c s) (lib : Linked c s) (h : At c s t (c.base+108))
    {i : Nat} (hi : i < c.a.q.topicCount) (cur : Cursor c t i) (total : t.readVReg64 16 = x) :
    ∃ u, Path c t (bodyEvents c i) u ∧ At c s u (c.base+380) ∧
      Cursor c u i ∧ u.readVReg64 16 = topicStep .arm64 c.a.q i x := by
  obtain ⟨u,r1,c1,x1,br⟩ := lookup e lib h hi cur total
  unfold bodyEvents
  by_cases on : configured c i
  · rw [if_pos on] at br ⊢
    obtain ⟨_,r2,h2,c2,x2⟩ := getCell e lib br.1 hi c1 x1 br.2
    obtain ⟨v,r3,h3,c3,x3⟩ := scoreActive e h2 hi c2 x2
    refine ⟨v,r1.append (r2.append (.localSteps r3)),h3,c3,?_⟩
    unfold configured at on
    simp only [topicStep,if_pos on]
    exact x3
  rw [if_neg on] at br ⊢
  rw [List.append_nil]
  unfold configured at on
  simp only [topicStep,if_neg on]
  exact ⟨u,r1,br,c1,x1⟩

def loopEvents (c : Call) (i : Nat) : Nat → List Event
  | 0 => (loopCheckEvents c i).map Event.localStep
  | n+1 =>
    ((loopCheckEvents c i).map Event.localStep ++ bodyEvents c i ++
      (advanceEvents c i).map Event.localStep) ++ loopEvents c (i+1) n

theorem scan (e : Boundary c s) (lib : Linked c s) (h : At c s t (c.base+100))
    {i : Nat} (cur : Cursor c t i) (total : t.readVReg64 16 = x)
    (n : Nat) (size : i+n = c.a.q.topicCount) :
    ∃ u, Path c t (loopEvents c i n) u ∧ At c s u (c.base+388) ∧
      Context c u ∧ u.readVReg64 16 = topics .arm64 c.a.q i x n := by
  induction n generalizing i t x with
  | zero =>
    obtain ⟨u,r1,h1,_,c1,x1⟩ := loopCheck e h (by omega) cur total
    rw [if_pos (show c.a.q.topicCount ≤ i by omega)] at h1
    exact ⟨u,.localSteps r1,h1,c1.toContext,x1⟩
  | succ n ih =>
    have hi : i < c.a.q.topicCount := by omega
    obtain ⟨_,r1,h1,_,c1,x1⟩ := loopCheck e h (by omega) cur total
    rw [if_neg (Nat.not_le_of_gt hi)] at h1
    obtain ⟨_,r2,h2,c2,x2⟩ := body e lib h1 hi c1 x1
    obtain ⟨_,r3,h3,_,c3,x3,j,idx,lim⟩ := advance e h2 hi c2 x2
    obtain ⟨u,r4,h4,c4,x4⟩ := ih h3 (i:=i+1) ⟨c3,idx,j,lim⟩ x3 (by omega)
    exact ⟨u,(((Path.localSteps r1).append r2).append (.localSteps r3)).append r4,h4,c4,x4⟩

end Libp2p.PeerScore.ARM64
