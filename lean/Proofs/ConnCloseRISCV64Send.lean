import Proofs.ConnCloseRISCV64Handle
import Models.ConnCloseRISCV64Send
import Proofs.ConnSendCloseRISCV64Equal
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem invokeSend (e : Boundary c p s) (env : SendEnvironment c p s)
    (valid : ConnSendClose.Valid c.a.q.send)
    (h : Held c p s t) (site : SendSite c t)
    (prev : marked c p s (project c.a (view p t)))
    (handle : (view p t).read64 (c.frame+48) = c.a.q.send.handle) :
    ∃ u, SendRun c p t u ∧ At c p s u (c.base+140) ∧
      sendState c p c.a.q.send (marked c p s) (project c.a (view p u)) := by
  obtain ⟨flags,extent,off,count⟩ := env.fields _ prev
  have data : ConnSendClose.Inputs (view p t).read64 c.a.connection c.a.actions (c.frame+48) c.a.q.send :=
    ⟨flags,extent,off,count,handle⟩
  obtain ⟨entry,inside⟩ := env.entry t h.stable h.frame site prev valid data
  obtain ⟨u,run,bnd,det⟩ := ConnSendClose.RISCV64.equal.termination _ _ _ entry
  obtain ⟨v,rv,st,pc,sp,_,post⟩ := ConnSendClose.RISCV64.equal.effects _ _ _ entry
  cases (det _ rv).symm
  obtain ⟨v,rv,foot,_⟩ := ConnSendClose.RISCV64.equal.memorySafety _ _ _ entry
  cases (det _ rv).symm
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



end Libp2p.ConnClose.RISCV64
