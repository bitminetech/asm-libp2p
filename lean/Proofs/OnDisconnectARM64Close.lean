import Proofs.OnDisconnectARM64Invoke0
import Models.OnDisconnectARM64Nested
import Proofs.ConnCloseARM64Equal

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {before : States c.a} {r : Round}

theorem invokeClose (e : Boundary c s) (env : CloseEnvironment c s before r)
    (h : Held c s t) (site : CloseSite c t)
    (prev : before (project c.a t.mem))
    (reason : t.mem.read64 (c.frame+40) = 7#64)
    (selected : t.mem.read64 (c.frame+48) = word (ConnClose.offset r.request)) :
    ∃ tr u, CloseRun c r t tr u ∧ At c s u (c.base+160) ∧
      (∀ j : Nat, c.localWord (c.frame+word j) → j+8 ≤ 96 →
        u.mem.read64 (c.frame+word j) = t.mem.read64 (c.frame+word j)) ∧
      closeState c r.request before (project c.a u.mem) := by
  obtain ⟨entry,inside⟩ := env t h.frame h.live site prev reason selected
  obtain ⟨tr,u,run,⟨_,post⟩,abi,foot⟩ := ConnClose.ARM64.verified entry
  have bnd := ConnClose.ARM64.bounded run
  have out (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) : ¬(c.inner r.request).owned x :=
    fun h => no (inside x h)
  have sub (x : Word) (no : ¬c.owned x) : ¬(c.inner r.request).owned x :=
    out x (fun hx => no (hx.imp_left nestedStack))
  have data : ConnClose.Inputs (c.inner r.request).a t.mem.read64 := by
    exact entry.1.inputs
  have frame : Same c s u.mem :=
    ⟨fun x no => (foot.cells x (sub x no)).trans (h.frame.cells x no),
      fun x n ok => foot.read x n (h.frame.read x n ok),
      fun x n ok => foot.write x n (h.frame.write x n ok)⟩
  have unchanged : Beyond c t.mem u.mem := by
    intro x no
    simp only [Memory.read8,foot.cells x (out x no)]
  obtain ⟨pc,sp,status,_,_,ctrl,regs,vec⟩ := abi
  have keep : kept s u :=
    ⟨ctrl.trans h.keep.1,fun j lo hi => (regs j lo hi).trans (h.keep.2.1 j lo hi),
      fun j a b => (vec j a b).trans (h.keep.2.2 j a b)⟩
  have atEnd : At c s u c.closeRet :=
    ⟨⟨status,frame,keep,h.saved.keep e unchanged⟩,pc.trans site.link,sp.trans site.stack⟩
  refine ⟨tr,u,⟨entry,site,run,bnd⟩,atEnd,shield e unchanged,t,u,prev,site,data,post,?_,rfl⟩
  · intro x hx no
    apply unchanged x
    exact fun h => h.elim (fun w => e.stackApart x (nestedStack w) hx) no


end Libp2p.OnDisconnect.ARM64
