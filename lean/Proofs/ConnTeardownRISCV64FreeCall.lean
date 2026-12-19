import Proofs.ConnTeardownRISCV64Invoke1
import Proofs.HeapFreeRISCV64Equal
import Models.ConnTeardownRISCV64Free
import Proofs.ConnTeardownTrail
import Proofs.ConnTeardownRISCV64Release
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

theorem invokeFree (e : Boundary c p s) (env : FreeEnvironment c p s before)
    (h : Held c p s t) (site : ReleaseSite c t) (prev : before (project c.a (view p t)))
    (data : HeapFree.Inputs (view p t).read64 c.a.state (c.frame+64) c.a.q.rx) :
    ∃ u, FreeRun c p t u ∧ At c p s u (c.base+804) ∧
      freeState c p c.a.q.rx before (project c.a (view p u)) := by
  obtain ⟨entry,inside⟩ := env.entry t h.stable h.frame site prev e.geometry.rx data
  have term : HeapFree.RISCV64.TerminationClaim := HeapFree.RISCV64.equal.termination
  obtain ⟨u,run,st,pc,sp,_,_,post⟩ := HeapFree.RISCV64.verified entry
  obtain ⟨_,_,bnd,_⟩ := term (c.rx c.a.q.rx) p t entry
  have foot := HeapFree.RISCV64.footprint entry post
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

theorem clearConnection (e : Boundary c p s) (env : FreeEnvironment c p s before)
    (h : At c p s t (c.base+776)) (prev : before (project c.a (view p t))) :
    ∃ u tr, ClearRun c p t u tr ∧ At c p s u (c.base+836) ∧
      clear (writeState c.a) c.a.connection (freeState c p c.a.q.rx before) (project c.a (view p u)) := by
  obtain ⟨a,ra,ha,ma,a0,a5⟩ := releaseAddress e h (env.fields _ prev).1
  obtain ⟨b,rb,hb,mb,b0,b1⟩ := releaseArgs e ha a0 a5
  obtain ⟨d,rd,hd,site,same,apart⟩ := toRelease e hb b0 b1
  have tr := Tracked.move (remember e (Tracked.start c.a c.frame (view p a)) 64 (c.a.q.rx.offset) (by decide) (by decide) (by decide)) mb
  have intact := carry (carry (show before (project c.a (view p a)) by rw [ma];exact prev) tr.1) same
  have pointer := (shield e apart 64 ⟨64,by decide,by decide,by decide,rfl⟩ (by decide)).trans (tr.read 64 _ rfl)
  obtain ⟨f,rf,hf,post⟩ := invokeFree e env hd site intact ⟨pointer,(env.fields _ intact).2⟩
  obtain ⟨g,rg,hg,mg,g4,g5⟩ := restoreAddress e hf
  obtain ⟨u,ru,hu,mu⟩ := clearParser e hg g4 g5
  refine ⟨u,(d,f),⟨(ra.append rb).append rd,rf,rg.append ru⟩,hu,?_⟩
  rw [mu,mg]
  exact ⟨_,⟨_,⟨_,⟨_,post,rfl⟩,rfl⟩,rfl⟩,rfl⟩

end Libp2p.ConnTeardown.RISCV64
