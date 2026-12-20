import Proofs.PeerScoreARM64Preserved
import Proofs.PeerScoreARM64ParamsBoundary
import Proofs.ParamsARM64Equal
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def parametersEvents (c : Call) (i : Nat) : List Event :=
  (Params.ARM64.path.map (Params.ARM64.eventAt c.params (c.frame+128) (c.a.state+1344) (c.a.topic i)
    (c.a.topic i+8) (c.a.state+920) (c.frame+136))).map Event.parameters

theorem invokeParams (e : Boundary c s) (lib : Linked c s)
    (h : At c s t c.params) {i : Nat} (hi : i < c.a.q.topicCount)
    (state : t.readReg64 .x0 = c.a.state) (arg1 : t.readReg64 .x1 = c.frame+128)
    (arg2 : t.readReg64 .x2 = c.frame+136) (link : t.readReg64 .lr = c.base+132)
    (input : t.mem.read64 (c.frame+128) = word i) :
    ∃ u, Path c t (parametersEvents c i) u ∧ At c s u (c.base+132) ∧ Preserved t u ∧
      u.mem.read64 (c.frame+136) = (if Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring then
        word (Params.paramsOffset c.a.table i) else 0) := by
  obtain ⟨entry,eq,loc⟩ := parametersBoundary e lib h hi state arg1 arg2 link input
  obtain ⟨u,_,run,_,pc,_,_,_,memory,env,regs⟩ := Params.ARM64.executes _ _ entry
  have changeMem := memory.trans eq
  have keep : Preserved t u := by
    refine ⟨env,fun i hi => regs i ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    bv_omega
  obtain ⟨back,result⟩ := keep.resume e h (pc.trans link) 136 (by decide) (by decide) (by decide) _ changeMem
  refine ⟨u,?_,back,keep,result⟩
  have path := Path.parameters (c:=c) entry run
  have output : t.readReg64 Params.ARM64.x2 = c.frame+136 := arg2
  rw [Params.ARM64.callTrace,arg1,output,Params.ARM64.tableField,Params.ARM64.flagsAddress,Params.ARM64.scoringAddress,loc,state] at path
  exact path

end Libp2p.PeerScore.ARM64
