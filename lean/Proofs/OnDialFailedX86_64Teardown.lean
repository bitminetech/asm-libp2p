import Proofs.OnDialFailedX86_64Search
import Models.OnDialFailedX86_64Nested
import Proofs.ConnTeardownX86_64Equal

namespace Libp2p.OnDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem invokeTeardown (e : Boundary rights c s) (env : TeardownEnvironment rights c s)
    (h : Held c s t) (site : TeardownSite c t)
    (prev : Untouched c.a (view s.mem) (view t.mem))
    (reason : (view t.mem).read64 (c.frame+40) = c.a.q.close.reason)
    (slot : (view t.mem).read64 (c.frame+48) = word (ConnTeardown.conn c.a.q.close))
    (time : (view t.mem).read64 c.a.now = c.a.q.close.now) :
    ∃ tr u, TeardownRun rights c t tr u ∧ At c s u (c.base+116) ∧
      (view u.mem).read64 (c.frame+48) = (view t.mem).read64 (c.frame+48) ∧
      closeState c c.a.q.close (initial c.a (view s.mem)) (project c.a (view u.mem)) := by
  obtain ⟨entry,inside⟩ := env t h.frame h.live site (funext fun x => (prev x.val x.property).symm) reason slot time
  obtain ⟨tr,u,run,⟨_,post⟩,abi,foot⟩ := ConnTeardown.X86_64.verified entry
  have bnd := ConnTeardown.X86_64.bounded entry.1.geometry run
  have out (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) : ¬(c.inner c.a.q.close).owned x :=
    fun h => no (inside x h)
  have sub (x : Word) (no : ¬c.owned x) : ¬(c.inner c.a.q.close).owned x :=
    out x (fun hx => no (hx.imp_left nestedStack))
  have data : ConnTeardown.Inputs (c.inner c.a.q.close).a (view t.mem).read64 := by
    rw [← show read t.mem = (view t.mem).read64 from funext (readView _)]
    exact entry.1.inputs
  have frame : Same c s u.mem := fun x no => (foot x (sub x no)).trans (h.frame x no)
  have unchanged : Beyond c (view t.mem) (view u.mem) := fun x no => foot x (out x no)
  obtain ⟨pc,sp,status,regs,ctrl⟩ := abi
  have keep : kept u = kept s := (Prod.ext regs ctrl : kept u = kept t).trans h.keep
  have top : u.regs.rsp = c.frame := by rw [sp,site.stack]; simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have atEnd : At c s u c.teardownRet :=
    ⟨⟨status,frame,keep,h.saved.keep e unchanged⟩,pc.trans site.link,top⟩
  refine ⟨tr,u,⟨entry,site,run,bnd⟩,atEnd,shield e unchanged 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide),t,u,?_,site,data,post,?_,rfl⟩
  · exact funext fun x => (prev x.val x.property).symm
  · intro x hx no
    apply unchanged x
    exact fun h => h.elim (fun w => e.stackApart x (nestedStack w) hx) no


end Libp2p.OnDialFailed.X86_64
