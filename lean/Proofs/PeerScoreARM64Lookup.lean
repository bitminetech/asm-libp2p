import Proofs.PeerScoreARM64PrepareParam
import Proofs.PeerScoreARM64JumpParam
import Proofs.PeerScoreARM64ReadParam
import Proofs.PeerScoreARM64ParamCheck
import Proofs.PeerScoreARM64ParamsCall
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def lookupEvents (c : Call) (i : Nat) :=
  ((prepareParamEvents c i ++ jumpParamEvents c i).map Event.localStep ++ parametersEvents c i) ++
    (readParamEvents c i ++ paramCheckEvents c i).map Event.localStep

def configured (c : Call) (i : Nat) :=
  Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring

instance (c : Call) (i : Nat) : Decidable (configured c i) := by unfold configured;infer_instance

theorem lookup (e : Boundary c s) (lib : Linked c s) (h : At c s t (c.base+108))
    {i : Nat} (hi : i < c.a.q.topicCount) (cur : Cursor c t i) (total : t.readVReg64 16 = x) :
    ∃ u, Path c t (lookupEvents c i) u ∧ Cursor c u i ∧ u.readVReg64 16 = x ∧
      if configured c i then At c s u (c.base+140) ∧ u.readReg64 .x0 = word (Params.paramsOffset c.a.table i)
      else At c s u (c.base+380) := by
  obtain ⟨_,r1,h1,m1,c1,x1⟩ := prepareParam e h hi cur total
  obtain ⟨a,r2,h2,m2,c2,x2,state,input,out,link⟩ := jumpParam e h1 hi c1 x1
  have slot : a.mem.read64 (c.frame+128) = word i := by rw [m2,m1,RandomBlock.store_load]
  obtain ⟨_,r3,h3,regs,res⟩ := invokeParams e lib h2 hi state input out link slot
  obtain ⟨_,r4,h4,_,c4,x4,val⟩ := readParam e h3 hi (regs.cursor c2) ((regs.fp 16).trans x2) res
  obtain ⟨u,r5,h5,_,c5,x5,v5⟩ := paramCheck e h4 hi c4 x4 val
  refine ⟨u,((Path.localSteps (r1.append r2)).append r3).append (.localSteps (r4.append r5)),c5,x5,?_⟩
  unfold configured
  by_cases on : Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring
  · have pos : word (Params.paramsOffset c.a.table i) ≠ 0#64 := by
      obtain ⟨pos,fit,_⟩ := Params.paramsBounds e.geometry.topics hi
      have small := e.geometry.stateRange
      intro eq
      have zero := congrArg BitVec.toNat eq
      rw [wordExact _ (by omega)] at zero
      change _ = 0 at zero
      omega
    simp only [if_pos on,if_neg pos] at h5 v5 ⊢
    exact ⟨h5,v5⟩
  simp only [if_neg on,if_true,show (0 : Word) = 0#64 from rfl] at h5 ⊢
  exact h5

end Libp2p.PeerScore.ARM64
