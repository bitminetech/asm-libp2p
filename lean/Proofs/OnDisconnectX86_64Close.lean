import Proofs.OnDisconnectX86_64Invoke0
import Models.OnDisconnectX86_64Nested
import Proofs.ConnCloseX86_64Equal

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {before : States c.a} {r : Round}

theorem invokeClose (e : Boundary rights c s) (env : CloseEnvironment rights c s before r)
    (h : Held c s t) (site : CloseSite c t)
    (prev : before (project c.a (view t.mem)))
    (reason : (view t.mem).read64 (c.frame+40) = 7#64)
    (selected : (view t.mem).read64 (c.frame+48) = word (ConnClose.offset r.request)) :
    ∃ tr u, CloseRun rights c r t tr u ∧ At c s u (c.base+186) ∧
      (∀ j : Nat, c.localWord (c.frame+word j) → j+8 ≤ 96 →
        (view u.mem).read64 (c.frame+word j) = (view t.mem).read64 (c.frame+word j)) ∧
      closeState c r.request before (project c.a (view u.mem)) := by
  obtain ⟨entry,inside⟩ := env t h.frame h.live site prev reason selected
  obtain ⟨tr,u,run,⟨_,post⟩,abi,foot⟩ := ConnClose.X86_64.verified entry
  have bnd := ConnClose.X86_64.bounded run
  have out (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) : ¬(c.inner r.request).owned x :=
    fun h => no (inside x h)
  have sub (x : Word) (no : ¬c.owned x) : ¬(c.inner r.request).owned x :=
    out x (fun hx => no (hx.imp_left nestedStack))
  have data : ConnClose.Inputs (c.inner r.request).a (view t.mem).read64 := by
    rw [← show read t.mem = (view t.mem).read64 from funext (readView _)]
    exact entry.1.inputs
  have frame : Same c s u.mem := fun x no => (foot x (sub x no)).trans (h.frame x no)
  have unchanged : Beyond c (view t.mem) (view u.mem) := fun x no => foot x (out x no)
  obtain ⟨pc,sp,status,regs,ctrl⟩ := abi
  have keep : kept u = kept s := (Prod.ext regs ctrl : kept u = kept t).trans h.keep
  have top : u.regs.rsp = c.frame := by rw [sp,site.stack]; simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have atEnd : At c s u c.closeRet :=
    ⟨⟨status,frame,keep,h.saved.keep e unchanged⟩,pc.trans site.link,top⟩
  refine ⟨tr,u,⟨entry,site,run,bnd⟩,atEnd,shield e unchanged,t,u,prev,site,data,post,?_,rfl⟩
  · intro x hx no
    apply unchanged x
    exact fun h => h.elim (fun w => e.stackApart x (nestedStack w) hx) no


end Libp2p.OnDisconnect.X86_64
