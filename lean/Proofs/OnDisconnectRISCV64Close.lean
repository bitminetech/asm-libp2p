import Proofs.OnDisconnectRISCV64Invoke0
import Models.OnDisconnectRISCV64Nested
import Proofs.ConnCloseRISCV64Equal
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {before : States c.a} {r : Round}

theorem invokeClose (e : Boundary c p s) (env : CloseEnvironment c p s before r)
    (h : Held c p s t) (site : CloseSite c t)
    (prev : before (project c.a (view p t)))
    (reason : (view p t).read64 (c.frame+40) = 7#64)
    (selected : (view p t).read64 (c.frame+48) = word (ConnClose.offset r.request)) :
    ∃ tr u, CloseRun c p r t tr u ∧ At c p s u (c.base+152) ∧
      (∀ j : Nat, c.localWord (c.frame+word j) → j+8 ≤ 96 →
        (view p u).read64 (c.frame+word j) = (view p t).read64 (c.frame+word j)) ∧
      closeState c p r.request before (project c.a (view p u)) := by
  obtain ⟨entry,inside⟩ := env t h.stable h.frame site prev reason selected
  obtain ⟨tr,u,run,⟨_,post⟩,abi,foot⟩ := ConnClose.RISCV64.verified entry
  have bnd := ConnClose.RISCV64.bounded run
  have out (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) : ¬(c.inner r.request).owned x :=
    fun h => no (inside x h)
  have sub (x : Word) (no : ¬c.owned x) : ¬(c.inner r.request).owned x :=
    out x (fun hx => no (hx.imp_left nestedStack))
  have data : ConnClose.Inputs (c.inner r.request).a (view p t).read64 := by
    rw [← show loadWord p t = (view p t).read64 from funext (readView _ _)]
    exact entry.1.inputs
  have frame : Same c p s u :=
    fun x ord no => (foot x ord (sub x no)).trans (h.frame x ord no)
  have same (x : Word) (ord : p.ordinary x) (no : ¬(c.nested x ∨ c.a.writes x)) :
      (view p u).read8 x = (view p t).read8 x := asByte e (foot x ord (out x no))
  have keep (j : Nat) (w : c.localWord (c.frame+word j)) (fit : j+8 ≤ 96) :
      (view p u).read64 (c.frame+word j) = (view p t).read64 (c.frame+word j) := by
    apply Unchanged.whole
    intro y hy
    have onStack := e.slot _ w y hy
    apply same y (e.stack y onStack)
    rintro (hn|hw)
    · exact e.splitStack y (hy.slice (by omega)) hn
    · exact e.stackApart y onStack (Args.writesData hw)
  have saved : Slots c s (view p u) := by
    apply h.saved.retain
    intro j lo hi a
    exact keep j ⟨j,lo,by omega,a,rfl⟩ (by omega)
  obtain ⟨st,pc,sp,_⟩ := abi
  have pass : Stable p t u := ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary,st.control⟩
  have atEnd : At c p s u c.closeRet := ⟨⟨chainStable h.stable pass,frame,saved⟩,pc,sp⟩
  refine ⟨tr,u,⟨entry,site,run,bnd⟩,atEnd,keep,t,u,prev,site,data,post,?_,rfl⟩
  · intro x hx no
    apply same x (e.data x hx)
    exact fun h => h.elim (fun w => e.stackApart x (nestedStack w) hx) no


end Libp2p.OnDisconnect.RISCV64
