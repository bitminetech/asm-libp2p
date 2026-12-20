import Proofs.PeerScoreARM64CapBranch
import Proofs.PeerScoreARM64ApplyCap
import Proofs.PeerScoreARM64DoApp
import Proofs.PeerScoreARM64ExcessBranch
import Proofs.PeerScoreARM64DoExcess
import Proofs.PeerScoreARM64PenaltyBranch
import Proofs.PeerScoreARM64DoPenalty
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def appEvents (c : Call) :=
  (capBranchEvents c ++ if Binary64.less .arm64 0 c.a.q.cap then applyCapEvents c else []) ++ doAppEvents c

theorem applyApp (e : Boundary c s) (h : At c s t (c.base+388)) (cur : Context c t)
    (total : t.readVReg64 16 = x) :
    ∃ u, Segment c.base t (appEvents c) u ∧ At c s u (c.base+420) ∧
      Context c u ∧ u.readVReg64 16 = application .arm64 c.a.q x := by
  obtain ⟨_,r1,h1,_,c1,x1,k⟩ := capBranch e h cur total
  change At c s _ (if Binary64.less .arm64 0 c.a.q.cap then c.base+400 else c.base+404) at h1
  unfold appEvents application
  by_cases pos : Binary64.less .arm64 0 c.a.q.cap = true
  · rw [if_pos pos] at h1
    rw [if_pos pos,if_pos pos]
    obtain ⟨_,r2,h2,_,c2,x2⟩ := applyCap e h1 c1 x1 k
    obtain ⟨u,r3,h3,_,c3,x3⟩ := doApp e h2 c2 x2
    exact ⟨u,(r1.append r2).append r3,h3,c3,x3⟩
  rw [if_neg pos] at h1
  rw [if_neg pos,if_neg pos,List.append_nil]
  obtain ⟨u,r3,h3,_,c3,x3⟩ := doApp e h1 c1 x1
  exact ⟨u,r1.append r3,h3,c3,x3⟩

def excessEvents (c : Call) :=
  excessBranchEvents c ++ if c.a.q.ipThreshold < count c.a.q then doExcessEvents c else []

theorem applyExcess (e : Boundary c s) (h : At c s t (c.base+448)) (cur : Context c t)
    (total : t.readVReg64 16 = x) (num : t.readReg64 .x0 = count c.a.q) :
    ∃ u, Segment c.base t (excessEvents c) u ∧ At c s u (c.base+484) ∧
      Context c u ∧ u.readVReg64 16 = colocation .arm64 c.a.q x := by
  obtain ⟨u1,r1,h1,_,c1,x1,a,b⟩ := excessBranch e h cur total num
  unfold excessEvents colocation
  by_cases pos : c.a.q.ipThreshold < count c.a.q
  · rw [if_pos pos] at h1
    rw [if_pos pos,if_pos pos]
    obtain ⟨u,r2,h2,_,c2,x2⟩ := doExcess e h1 c1 x1 a b
    exact ⟨u,r1.append r2,h2,c2,x2⟩
  rw [if_neg pos] at h1
  rw [if_neg pos,if_neg pos,List.append_nil]
  exact ⟨u1,r1,h1,c1,x1⟩

def penaltyEvents (c : Call) :=
  penaltyBranchEvents c ++ if Binary64.less .arm64 c.a.q.behaviourThreshold c.a.q.behaviour = true then doPenaltyEvents c else []

theorem applyPenalty (e : Boundary c s) (h : At c s t (c.base+484)) (cur : Context c t)
    (total : t.readVReg64 16 = x) :
    ∃ u, Segment c.base t (penaltyEvents c) u ∧ At c s u (c.base+520) ∧
      Context c u ∧ u.readVReg64 16 = penalty .arm64 c.a.q x := by
  obtain ⟨u1,r1,h1,_,c1,x1,a,b⟩ := penaltyBranch e h cur total
  unfold penaltyEvents penalty
  by_cases pos : Binary64.less .arm64 c.a.q.behaviourThreshold c.a.q.behaviour = true
  · rw [if_pos pos] at h1
    rw [if_pos pos,if_pos pos]
    obtain ⟨u,r2,h2,_,c2,x2⟩ := doPenalty e h1 c1 x1 a b
    exact ⟨u,r1.append r2,h2,c2,x2⟩
  rw [if_neg pos] at h1
  rw [if_neg pos,if_neg pos,List.append_nil]
  exact ⟨u1,r1,h1,c1,x1⟩

end Libp2p.PeerScore.ARM64
