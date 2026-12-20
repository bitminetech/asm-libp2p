import Proofs.RpcPartialARM64Invoke0
import Models.RpcPartialARM64Find
import Proofs.TopicFindARM64Equal
import Proofs.RpcPartialBytes

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem findCall (e : Boundary c s) (env : FindEnvironment c s)
    (h : Held c s t) (site : FindSite c t) (f : Fields) (valid : TopicFind.Valid (query c.a.q f))
    (data : TopicFind.DataAt t.mem.read64 t.mem.read8 c.a.state (c.frame+192) (query c.a.q f)) :
    ∃ u, FindRun c f t u ∧ At c s u (c.base+460) ∧
      u.mem = t.mem.write64 (c.frame+464) (index c.a.q f) := by
  have entry := env f valid t h.frame h.live site data

  let u := TopicFind.ARM64.roll t (TopicFind.ARM64.callSites (query c.a.q f))
  obtain ⟨exec,pc,_,memory,_,obs⟩ := TopicFind.ARM64.call_execution entry
  obtain ⟨same,regs⟩ := TopicFind.ARM64.abi_roll t (TopicFind.ARM64.callSites (query c.a.q f))
  have run : TopicFind.ARM64.Run c.find t u (query c.a.q f) := by
    unfold TopicFind.ARM64.Run
    rw [← obs]
    exact exec.observed
  have live : u.status = .Running := (congrArg State.status same).trans h.live
  have sp : u.sp = c.frame := (congrArg State.sp same).trans site.stack
  have raw : u.mem = poke t.mem (c.frame+464) (index c.a.q f) := by
    refine memory.trans ?_
    unfold TopicFind.ARM64.expected
    rw [site.output];rfl
  have frame : Same c s u.mem := by rw [raw];exact Same.writeAt e h.frame (.inl ⟨464,by decide,by decide,by decide,rfl⟩) _
  have control : retained u = retained t := by
    unfold retained ScoreMeshLeave.ARM64.retained
    rw [same]
  have vectors : u.vregs = t.vregs := by exact (congrArg State.vregs same : (ambient u).vregs = (ambient t).vregs)
  refine ⟨u,⟨entry,site,run⟩,⟨⟨live,frame,⟨control.trans h.keep.1,?_,?_⟩,?_⟩,
    pc.trans site.link,sp⟩,raw⟩
  · intro j lo hi
    apply Eq.trans _ (h.keep.2.1 j lo hi)
    apply regs
    simp only [List.mem_cons,List.not_mem_nil]
    intro bad
    rcases bad with h|h|h|h|h|h|h|h|h|h|h|h|h <;> first | contradiction | subst j; revert lo; decide
  · intro j ne0 ne1
    simpa only [State.readVReg128,vectors] using h.keep.2.2 j ne0 ne1
  · rw [raw]
    exact Slots.scratch e h.saved 464 (by decide) (by decide) (by decide) _

end Libp2p.RpcPartial.ARM64
