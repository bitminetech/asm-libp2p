import Proofs.ConnTeardownRISCV64Invoke0
import Proofs.StreamKillRISCV64Equal
import Models.ConnTeardownRISCV64Drain
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {r : StreamKill.Request}

theorem executeKill (e : Boundary c p s) (env : StreamEnvironment c p s)
    {done tail : List StreamKill.Request} (atHead : c.a.q.streams = done ++ r :: tail)
    (hr : Member c.a.q r) (h : Held c p s t) (site : KillSite c t)
    (before : prior c p s done (project c.a (view p t)))
    (data : StreamKill.Inputs (view p t).read64 c.a.state (c.frame+64) c.a.actions r) :
    ∃ u, KillRun c p r t u ∧ At c p s u (c.base+356) ∧
      killState c p r (prior c p s done) (project c.a (view p u)) := by
  obtain ⟨entry,inside⟩ := env.entry done r tail atHead t h.stable h.frame site before hr.valid data
  obtain ⟨u,run,st,pc,sp,_,_,post,foot,_⟩ := StreamKill.RISCV64.verified entry
  have term : StreamKill.RISCV64.TerminationClaim := StreamKill.RISCV64.equal.termination
  obtain ⟨_,_,bnd,_⟩ := term (c.victim r) p t entry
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
  refine ⟨u,⟨entry,site,run,bnd⟩,⟨⟨chainStable h.stable stable,frame,h.saved.keep e unchanged⟩,pc,sp⟩,t,before,site,data,?_⟩
  exact congrArg (project c.a) (viewEq (p:=p) post).symm

end Libp2p.ConnTeardown.RISCV64
