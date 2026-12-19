import Proofs.ConnTeardownARM64Invoke1
import Proofs.PeerDownARM64Equal
import Models.ConnTeardownARM64Depart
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

theorem invokeDown (e : Boundary c s) (env : DepartEnvironment c s before)
    (h : Held c s t) (site : DepartSite c t) (prev : before (project c.a t.mem))
    (data : PeerDown.Inputs (c.a.departure (c.frame+64)) t.mem.read64) :
    ∃ u, DepartRun c t u ∧ At c s u (c.base+656) ∧
      downState c c.a.q.down before (project c.a u.mem) := by
  obtain ⟨entry,inside⟩ := env.entry t h.frame h.live site prev data
  obtain ⟨xs,plan,d,u,run,value,abi,foot,nested,bnd,_⟩ := PeerDown.ARM64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem.cells x = t.mem.cells x :=
    foot.2.2 x (fun hy => no (inside x hy))
  have unchanged : Beyond c t.mem u.mem := by
    intro x no
    simp only [Memory.read8,outside x no]
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have frame : Same c s u.mem := by
    refine ⟨fun x no => (outside x (sub x no)).trans (h.frame.cells x no),?_,?_⟩
    · intro x n ok
      exact foot.2.1 x n (h.frame.read _ _ ok)
    · intro x n ok
      rw [Memory.canWrite,allPerm_congr foot.1]
      exact h.frame.write _ _ ok
  obtain ⟨pc,sp,status,ctrl,reg,vec⟩ := abi
  have control : retained u = retained t := by unfold retained; rw [ctrl]
  have keep : kept s u := by
    refine ⟨control.trans h.keep.1,fun j lo hi => (reg j (by omega)).trans (h.keep.2.1 j lo hi),?_⟩
    exact fun j a b => (vec j a b).trans (h.keep.2.2 j a b)
  exact ⟨u,⟨entry,site,xs,plan,d,run,nested,bnd⟩,⟨⟨status.trans h.live,frame,keep,h.saved.keep e unchanged⟩,pc.trans site.link,sp.trans site.stack⟩,t,d,u,prev,site,data,value,rfl⟩

end Libp2p.ConnTeardown.ARM64
