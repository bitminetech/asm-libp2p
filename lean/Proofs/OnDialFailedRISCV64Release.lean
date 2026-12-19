import Proofs.OnDialFailedRISCV64Search
import Models.OnDialFailedRISCV64Nested
import Proofs.ConnFreeRISCV64Equal
noncomputable section

namespace Libp2p.OnDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem invokeRelease (e : Boundary c p s) (env : ReleaseEnvironment c p s) (valid : ConnFree.Valid c.a.q.free)
    (h : Held c p s t) (site : ReleaseSite c t) (prev : ready c p s (project c.a (view p t)))
    (data : ConnFree.Inputs (view p t).read64 c.a.state (c.frame+48) c.a.q.free) :
    ∃ u, ReleaseRun c p t u ∧ At c p s u (c.base+116) ∧
      releaseState c p c.a.q.free (ready c p s) (project c.a (view p u)) := by
  obtain ⟨entry,inside⟩ := env.entry t h.stable h.frame site prev valid data
  obtain ⟨u,run,st,pc,sp,_,_,post,foot⟩ := ConnFree.RISCV64.verified entry
  have bnd := ConnFree.RISCV64.bound run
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
    refine ⟨fun r hv _ _ => st.registers r (by cases r <;> first | rfl | contradiction),st.tags,st.effects,st.cycles,st.choices,st.ordinary,?_⟩
    rw [st.registers .fcsr rfl,st.registers .mstatus rfl]
    exact .same _ _
  refine ⟨u,⟨entry,site,run,bnd⟩,⟨⟨chainStable h.stable stable,frame,h.saved.keep e unchanged⟩,pc,sp⟩,t,prev,site,data,?_⟩
  exact congrArg (project c.a) (viewEq (p:=p) post).symm


end Libp2p.OnDialFailed.RISCV64
