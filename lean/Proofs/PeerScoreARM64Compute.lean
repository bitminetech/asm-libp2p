import Proofs.PeerScoreARM64Enter
import Proofs.PeerScoreARM64Initialize
import Proofs.PeerScoreARM64EnabledBranch
import Proofs.PeerScoreARM64Start
import Proofs.PeerScoreARM64Topics
import Proofs.PeerScoreARM64Global
import Proofs.PeerScoreARM64Colocation
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def computeEvents (c : Call) :=
  (leadEvents c ++ initializeEvents c ++ enabledBranchEvents c).map Event.localStep ++
  if c.a.q.scoring = 0 then [] else
    startEvents c ++ loopEvents c 0 c.a.q.topicCount ++ (appEvents c).map Event.localStep ++
    colocationEvents c ++ (excessEvents c ++ penaltyEvents c).map Event.localStep

theorem compute (e : Boundary c s) (lib : Linked c s) :
    ∃ u, Path c s (computeEvents c) u ∧ At c s u (c.base+520) ∧
      Context c u ∧ u.readVReg64 16 = (reference .arm64 c.a.q).2 := by
  obtain ⟨_,r1,h1,state,peer,now,out⟩ := enter e
  obtain ⟨_,r2,h2,_,a,b,d,f,r0,r9,z⟩ := initializeScore e h1 state peer now out
  obtain ⟨u,r3,h3,_,c3,p3,x3⟩ := enabledBranch e h2 ⟨a,b,d,f⟩ r0 r9 z
  have run := Path.localSteps (c:=c) ((r1.append r2).append r3)
  change At c s u (if c.a.q.scoring = 0 then c.base+520 else c.base+60) at h3
  by_cases off : c.a.q.scoring = 0
  · rw [if_pos off] at h3
    simp only [computeEvents,reference,if_pos off,List.append_nil]
    exact ⟨u,run,h3,c3,x3⟩
  rw [if_neg off] at h3
  obtain ⟨_,r4,h4,c4,x4⟩ := start e lib h3 c3 p3 x3
  obtain ⟨_,r5,h5,c5,x5⟩ := scan e lib h4 c4 x4 _ (Nat.zero_add _)
  obtain ⟨_,r6,h6,c6,x6⟩ := applyApp e h5 c5 x5
  obtain ⟨_,r7,h7,c7,x7,num⟩ := colocationCount e lib h6 c6 x6
  obtain ⟨_,r8,h8,c8,x8⟩ := applyExcess e h7 c7 x7 num
  obtain ⟨v,r9,h9,c9,x9⟩ := applyPenalty e h8 c8 x8
  simp only [computeEvents,reference,if_neg off]
  exact ⟨v,run.append ((((r4.append r5).append (.localSteps r6)).append r7).append
    (.localSteps (r8.append r9))),h9,c9,x9⟩

end Libp2p.PeerScore.ARM64
