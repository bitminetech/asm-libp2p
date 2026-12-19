import Proofs.ConnTeardownRISCV64Invoke0
import Proofs.GossipPeerUpRISCV64Equal
import Models.ConnTeardownRISCV64Restart
import Proofs.ConnTeardownTrail
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}

theorem invokeUp (e : Boundary c p s) (env : RestartEnvironment c p s before)
    (h : Held c p s t) (site : RestartSite c t) (prev : handed c before (project c.a (view p t)))
    (valid : GossipPeerUp.Valid c.a.q.up)
    (data : GossipPeerUp.Inputs (view p t).read64 c.a.state (c.frame+64) c.a.q.up) :
    ∃ u, RestartRun c p t u ∧ At c p s u (c.base+572) ∧
      upState c p c.a.q.up (handed c before) (project c.a (view p u)) := by
  obtain ⟨entry,inside⟩ := env.entry t h.stable h.frame site prev valid data
  have term : GossipPeerUp.RISCV64.TerminationClaim := GossipPeerUp.RISCV64.equal.termination
  obtain ⟨u,run,⟨st,pc,sp,_,_,post,foot⟩,_⟩ := GossipPeerUp.RISCV64.verified entry
  obtain ⟨_,_,bnd,_⟩ := term (c.up c.a.q.up) p t entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem[x.toNat]? = t.mem[x.toNat]? := by
    apply foot
    intro y hy eq
    rw [e.flat] at eq
    subst y
    exact no (inside x hy)
  have unchanged : Beyond c (view p t) (view p u) := by
    intro x no
    exact asByte e (outside x no)
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have frame : Same c p s u := by
    intro x ord no
    exact Eq.trans (outside x (sub x no)) (h.frame x ord no)
  have stable : Stable p t u := by
    refine ⟨fun r hv _ _ => st.registers r hv,st.tags,st.effects,st.cycles,st.choices,st.ordinary,?_⟩
    rw [st.registers .fcsr rfl,st.registers .mstatus rfl]
    exact .same _ _
  refine ⟨u,⟨entry,site,run,bnd⟩,⟨⟨chainStable h.stable stable,frame,h.saved.keep e unchanged⟩,pc,sp⟩,t,prev,site,data,?_⟩
  exact congrArg (project c.a) (viewEq (p:=p) post).symm

end Libp2p.ConnTeardown.RISCV64
