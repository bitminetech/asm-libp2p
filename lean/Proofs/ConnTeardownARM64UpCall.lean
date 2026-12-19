import Proofs.ConnTeardownARM64Invoke0
import Proofs.GossipPeerUpARM64Equal
import Models.ConnTeardownARM64Restart
import Proofs.ConnTeardownTrail

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}


open GossipPeerUp GossipPeerUp.ARM64 in
theorem upReadable {b : Word} {q : GossipPeerUp.Request} (entry : GossipPeerUp.ARM64.CallBoundary b t q) :
    ∀ a n, t.mem.canRead a n = true → (GossipPeerUp.ARM64.result b t q).canRead a n = true := by
  intro a n start
  obtain ⟨_,_,_,_,st,_⟩ := GossipPeerUp.ARM64.tryOpen entry
  have read := (GossipPeerUp.ARM64.allChanges st).2.1 a n start
  by_cases zero : GossipPeerUp.opened q = 0
  · simp only [GossipPeerUp.ARM64.result,GossipPeerUp.reference,if_pos zero]
    exact read
  · simp only [GossipPeerUp.ARM64.result,GossipPeerUp.reference,if_neg zero]
    exact PeerEvict.ARM64.writeWordReadable _ _ _ (PeerEvict.ARM64.writeWordReadable _ _ _ read)

theorem invokeUp (e : Boundary c s) (env : RestartEnvironment c s before)
    (h : Held c s t) (site : RestartSite c t) (prev : handed c before (project c.a t.mem))
    (valid : GossipPeerUp.Valid c.a.q.up)
    (data : GossipPeerUp.Inputs t.mem.read64 c.a.state (c.frame+64) c.a.q.up) :
    ∃ u, RestartRun c t u ∧ At c s u (c.base+576) ∧
      upState c c.a.q.up (handed c before) (project c.a u.mem) := by
  obtain ⟨entry,inside⟩ := env.entry t h.frame h.live site prev valid data
  have term : GossipPeerUp.ARM64.TerminationClaim := GossipPeerUp.ARM64.equal.termination
  obtain ⟨u,run,⟨abi,_,post,foot⟩,_⟩ := GossipPeerUp.ARM64.verified entry
  obtain ⟨v,_,unique,bnd⟩ := term c.restart t c.a.q.up entry
  have eq := unique _ run
  subst v
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.cells x = t.mem.cells x :=
    foot.2 x (fun hy => no (inside x hy))
  have unchanged : Beyond c t.mem u.mem := by
    intro x no
    simp only [Memory.read8,outside x no]
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have frame : Same c s u.mem := by
    refine ⟨fun x no => (outside x (sub x no)).trans (h.frame.cells x no),?_,?_⟩
    · intro x n ok
      rw [post]
      exact (upReadable entry) x n (h.frame.read _ _ ok)
    · intro x n ok
      rw [Memory.canWrite,allPerm_congr foot.1]
      exact h.frame.write _ _ ok
  have reg := abi.2.2
  have same := abi.2.1
  have status : u.status = t.status := by exact (congrArg State.status same : (ambient u).status = (ambient t).status)
  have sp : u.sp = t.sp := by exact (congrArg State.sp same : (ambient u).sp = (ambient t).sp)
  have control : retained u = retained t := by
    unfold retained ScoreMeshLeave.ARM64.retained
    rw [same]
  have vectors : u.vregs = t.vregs := by exact (congrArg State.vregs same : (ambient u).vregs = (ambient t).vregs)
  have pc := abi.1
  have keep : kept s u := by
    refine ⟨control.trans h.keep.1,fun j lo hi => (reg j (by omega)).trans (h.keep.2.1 j lo hi),?_⟩
    intro j ne0 ne1
    simpa only [State.readVReg128,vectors] using h.keep.2.2 j ne0 ne1
  refine ⟨u,⟨entry,site,run,bnd⟩,⟨⟨status.trans h.live,frame,keep,h.saved.keep e unchanged⟩,pc.trans site.link,sp.trans site.stack⟩,t,prev,site,data,?_⟩
  rw [post]

end Libp2p.ConnTeardown.ARM64
