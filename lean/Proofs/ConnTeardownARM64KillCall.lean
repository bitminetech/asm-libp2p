import Proofs.ConnTeardownARM64Invoke0
import Proofs.StreamKillARM64Equal
import Models.ConnTeardownARM64Drain

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {r : StreamKill.Request}


open StreamKill.ARM64 in
theorem killReadable {b : Word} (entry : StreamKill.ARM64.CallBoundary b t r) :
    ∀ a n, t.mem.canRead a n = true → (StreamKill.ARM64.result b t r).canRead a n = true := by
  intro a n start
  exact readable b (nested b t r) r ((changes entry).2.1 a n start)

theorem executeKill (e : Boundary c s) (env : StreamEnvironment c s)
    {done tail : List StreamKill.Request} (atHead : c.a.q.streams = done ++ r :: tail)
    (hr : Member c.a.q r) (h : Held c s t) (site : KillSite c t)
    (before : prior c s done (project c.a t.mem))
    (data : StreamKill.Inputs t.mem.read64 c.a.state (c.frame+64) c.a.actions r) :
    ∃ u, KillRun c r t u ∧ At c s u (c.base+356) ∧
      killState c r (prior c s done) (project c.a u.mem) := by
  obtain ⟨entry,inside⟩ := env.entry done r tail atHead t h.frame h.live site before hr.valid data
  obtain ⟨u,run,abi,_,post,foot⟩ := StreamKill.ARM64.verified entry
  have term : StreamKill.ARM64.TerminationClaim := StreamKill.ARM64.equal.termination
  obtain ⟨v,_,unique,bnd⟩ := term c.kill t r entry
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
      exact (killReadable entry) x n (h.frame.read _ _ ok)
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
  refine ⟨u,⟨entry,site,run,bnd⟩,⟨⟨status.trans h.live,frame,keep,h.saved.keep e unchanged⟩,pc.trans site.link,sp.trans site.stack⟩,t,before,site,data,?_⟩
  rw [post]

end Libp2p.ConnTeardown.ARM64
