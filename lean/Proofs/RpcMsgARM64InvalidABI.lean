import Proofs.RpcMsgARM64Invoke1
import Models.RpcMsgARM64Invalid
import Proofs.ScoreInvalidARM64Equal
import Proofs.RpcMsgScoreData

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem returnedControl {b : Word} {q : ScoreInvalid.Request}
    (e : ScoreInvalid.ARM64.CallBoundary b t q) (r : ScoreInvalid.ARM64.Execution b t u q)
    (abi : ScoreInvalid.ARM64.ABI b t u q) : retained u = retained t := by
  by_cases h : ScoreInvalid.active q
  · obtain ⟨sc,used,cfg⟩ := (ScoreInvalid.outcome q).mp h
    obtain ⟨w,prefixRun,ready⟩ := ScoreInvalid.ARM64.found e sc used cfg
    obtain ⟨v,rv,_,_,_,_,_,same,_⟩ := BehaviourPenalty.ARM64.executes _ _ (e.update h w ready)
    obtain ⟨mw,_,_,_,ptr,src,_,env,_⟩ := ready
    have done : ScoreInvalid.ARM64.Execution b t v q := by
      refine ⟨w,prefixRun,?_⟩
      rw [if_pos h]
      refine ⟨rv,?_⟩
      change w.readReg64 .x0 = _ at ptr
      change w.readReg64 BehaviourPenalty.ARM64.x1 = _ at src
      rw [BehaviourPenalty.ARM64.callTrace,ScoreInvalid.ARM64.extra,ptr,src]
    rw [ScoreInvalid.ARM64.unique r done]
    have keep := congrArg retained same
    have last := congrArg retained env
    change retained v = retained w at keep
    change retained w = retained t at last
    exact keep.trans last
  · rw [ScoreInvalid.ARM64.ABI,if_neg h] at abi
    have same := congrArg retained abi.2.1
    exact same

end Libp2p.RpcMsg.ARM64
