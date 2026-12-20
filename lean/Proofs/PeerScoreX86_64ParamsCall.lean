import Proofs.PeerScoreX86_64Preserved
import Proofs.PeerScoreX86_64ParamsBoundary
import Proofs.ParamsX86_64Equal
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

def parametersEvents (c : Call) (i : Nat) : List Event :=
  (Params.X86_64.path.map (Params.X86_64.eventAt c.params (c.frame+64) (c.a.state+1344) (c.a.topic i) (c.a.topic i+8) (c.a.state+920)
    (c.frame+72) (c.frame-8))).map Event.parameters

theorem invokeParams (e : Boundary rights c s) (lib : Linked rights c s)
    (h : Via c s t c.params) {i : Nat} (hi : i < c.a.q.topicCount)
    (state : t.regs.rdi = c.a.state) (arg1 : t.regs.rsi = c.frame+64)
    (arg2 : t.regs.rdx = c.frame+72) (link : t.mem.readSize .q t.regs.rsp = c.base+146)
    (input : t.mem.readSize .q (c.frame+64) = word i) :
    ∃ u, Path rights c t (parametersEvents c i) u ∧ At c s u (c.base+146) ∧ Preserved t u ∧
      u.mem = poke t.mem (c.frame+72) ((if Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring then word (Params.paramsOffset c.a.table i) else 0)) ∧
      peek u.mem (c.frame+72) = (if Params.active (c.a.q.topic i).used (c.a.q.topic i).flags c.a.q.scoring then word (Params.paramsOffset c.a.table i) else 0) := by
  obtain ⟨entry,eq,loc⟩ := parametersBoundary e lib h hi state arg1 arg2 link input
  obtain ⟨u,_,run,_,pc,sp,live,memory,regs,env,_⟩ := Params.X86_64.executes _ _ entry
  have changeMem := memory.trans eq
  have keep : Preserved t u := ⟨env,
    regs .rbx (by simp),regs .rbp (by simp),regs .r12 (by simp),
    regs .r13 (by simp),regs .r14 (by simp),regs .r15 (by simp)⟩
  obtain ⟨back,result⟩ := keep.resume e h (pc.trans link) live sp 72 (by decide) (by decide) _ changeMem
  refine ⟨u,?_,back,keep,changeMem,result⟩
  have path := Path.parameters (rights:=rights) (c:=c) entry run
  rw [Params.X86_64.callTrace,arg1,arg2,h.stack,Params.X86_64.flagsAddress,loc,Params.X86_64.tableField,Params.X86_64.scoringAddress,state] at path
  exact path

end Libp2p.PeerScore.X86_64
