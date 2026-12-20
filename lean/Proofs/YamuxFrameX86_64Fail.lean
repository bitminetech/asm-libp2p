import Proofs.YamuxFrameX86_64Invoke1
import Models.YamuxFrameX86_64Nested
import Proofs.MuxErrorX86_64Equal

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {before : States c.a}

theorem invokeFail (e : Boundary rights c s) (env : FailEnvironment rights c s before)
    (h : Held c s t) (site : FailSite c t)
    (prev : before (project c.a (view t.mem)))
    (selected : (view t.mem).read64 c.a.input = word (MuxError.offset c.a.q.error)) :
    ∃ tr u, FailRun rights c t tr u ∧ At c s u (c.base+1254) ∧
      (∀ j : Nat, c.localWord (c.frame+word j) → j+8 ≤ 256 →
        (view u.mem).read64 (c.frame+word j) = (view t.mem).read64 (c.frame+word j)) ∧
      failState c c.a.q.error before (project c.a (view u.mem)) := by
  obtain ⟨entry,inside⟩ := env t h.frame h.live site prev selected
  obtain ⟨tr,u,run,⟨_,post⟩,abi,foot⟩ := MuxError.X86_64.verified entry
  have bnd := MuxError.X86_64.bounded run
  have out (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) : ¬(c.inner c.a.q.error).owned x :=
    fun h => no (inside x h)
  have sub (x : Word) (no : ¬c.owned x) : ¬(c.inner c.a.q.error).owned x :=
    out x (fun hx => no (hx.imp_left nestedStack))
  have data : MuxError.Inputs (c.inner c.a.q.error).a (view t.mem).read64 := by
    rw [← show read t.mem = (view t.mem).read64 from funext (readView _)]
    exact entry.1.inputs
  have frame : Same c s u.mem := fun x no => (foot x (sub x no)).trans (h.frame x no)
  have unchanged : Beyond c (view t.mem) (view u.mem) := fun x no => foot x (out x no)
  obtain ⟨pc,sp,status,regs,ctrl⟩ := abi
  have keep : kept u = kept s := (Prod.ext regs ctrl : kept u = kept t).trans h.keep
  have top : u.regs.rsp = c.frame := by rw [sp,site.stack]; simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have atEnd : At c s u c.failRet :=
    ⟨⟨status,frame,keep,h.saved.keep e unchanged⟩,pc.trans site.link,top⟩
  refine ⟨tr,u,⟨entry,site,run,bnd⟩,atEnd,shield e unchanged,t,u,prev,site,data,post,?_,rfl⟩
  · intro x hx no
    apply unchanged x
    exact fun h => h.elim (fun w => e.stackApart x (nestedStack w) hx) no


end Libp2p.YamuxFrame.X86_64
