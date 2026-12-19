import Proofs.QDialFailedRISCV64Search
import Models.QDialFailedRISCV64Reason
import Proofs.QReasonRISCV64Equal
noncomputable section

namespace Libp2p.QDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem ReasonRun.unique (x : ReasonRun c p s t) (y : ReasonRun c p s u) : t = u := by
  obtain ⟨_,_,_,_,det⟩ := QReason.RISCV64.equal.termination _ _ _ _ _ _ x.entry
  exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm

theorem invokeReason (e : Boundary c p s) (env : ReasonEnvironment c p s)
    (h : Held c p s t) (site : ReasonSite c t) (prev : Untouched c.a (view p s) (view p t)) :
    ∃ u, ReasonRun c p t u ∧ At c p s u (c.base+92) ∧
      (view p u) = (view p t).write64 (c.frame+40) (QReason.translate c.a.q.raw) := by
  have en := env t h.stable h.frame site (funext fun x => (prev x.val x.property).symm)
  have raw : (view p t).read64 (c.a.input+8) = c.a.q.raw := by
    have read : Unchanged (view p s) (view p t) (c.a.input+8) 8 := by
      intro x hx
      exact prev x (Args.data_of (p:=c.a.input) (n:=16) (by simp [Args.buffers]) (hx.slice (by decide)))
    rw [read.whole]
    exact (initialData e).raw
  obtain ⟨u,all,⟨st,ordinary⟩,_,mem⟩ := QReason.RISCV64.refinement en
  have run := all.serial
  obtain ⟨v,rv,pc,_,det⟩ := QReason.RISCV64.equal.termination _ _ _ _ _ _ en
  have vu := (det _ _ run).1
  have back : u.regs.get? .PC = some c.reasonRet := vu ▸ pc
  have sp := (st.registers .x2 rfl).trans site.stack
  change u.mem = (storeWord p t (c.frame+40) (QReason.translate (loadWord p t (c.a.input+8)))).mem at mem
  rw [readView,raw] at mem
  have viewMem := (viewEq (p:=p) mem).trans (writeView e _ _ _)
  have pass : Stable p t u := by
    refine ⟨fun r hr _ _ => st.registers r (by cases r <;> first | rfl | contradiction),
      st.tags,st.effects,st.cycles,st.choices,ordinary,?_⟩
    rw [st.registers .fcsr rfl,st.registers .mstatus rfl]
    exact .same _ _
  have saved : Slots c s (view p u) := by
    rw [viewMem]
    apply h.saved.retain
    intro j lo hi al
    exact savedWord e _ (c.frame+40) (c.frame+word j) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨j,lo,by omega,al,rfl⟩ (by
      intro eq
      have hn := congrArg BitVec.toNat (show word j = word 40 by simpa [word] using eq.symm)
      simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show 40 < 2^64 by decide)] at hn
      omega)
  have frame : Same c p s u := by
    intro a ok no
    rw [mem]
    exact h.frame.store e (.inl ⟨40,by decide,by decide,by decide,rfl⟩) _ _ ok no
  exact ⟨u,⟨en,site,run⟩,⟨⟨chainStable h.stable pass,frame,saved⟩,back,sp⟩,viewMem⟩

end Libp2p.QDialFailed.RISCV64
