import Proofs.YamuxFrameARM64Invoke1
import Models.YamuxFrameARM64Nested
import Proofs.MuxErrorARM64Equal

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {before : States c.a}

theorem invokeFail (e : Boundary c s) (env : FailEnvironment c s before)
    (h : Held c s t) (site : FailSite c t)
    (prev : before (project c.a t.mem))
    (selected : t.mem.read64 c.a.input = word (MuxError.offset c.a.q.error)) :
    ∃ tr u, FailRun c t tr u ∧ At c s u (c.base+1040) ∧
      (∀ j : Nat, c.localWord (c.frame+word j) → j+8 ≤ 256 →
        u.mem.read64 (c.frame+word j) = t.mem.read64 (c.frame+word j)) ∧
      failState c c.a.q.error before (project c.a u.mem) := by
  obtain ⟨entry,inside⟩ := env t h.frame h.live site prev selected
  obtain ⟨tr,u,run,⟨_,post⟩,abi,foot⟩ := MuxError.ARM64.verified entry
  have bnd := MuxError.ARM64.bounded run
  have out (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) : ¬(c.inner c.a.q.error).owned x :=
    fun h => no (inside x h)
  have sub (x : Word) (no : ¬c.owned x) : ¬(c.inner c.a.q.error).owned x :=
    out x (fun hx => no (hx.imp_left nestedStack))
  have data : MuxError.Inputs (c.inner c.a.q.error).a t.mem.read64 := by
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
  have atEnd : At c s u c.failRet :=
    ⟨⟨status,frame,keep,h.saved.keep e unchanged⟩,pc.trans site.link,sp.trans site.stack⟩
  refine ⟨tr,u,⟨entry,site,run,bnd⟩,atEnd,shield e unchanged,t,u,prev,site,data,post,?_,rfl⟩
  · intro x hx no
    apply unchanged x
    exact fun h => h.elim (fun w => e.stackApart x (nestedStack w) hx) no


end Libp2p.YamuxFrame.ARM64
