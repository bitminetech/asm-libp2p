import Proofs.OnDialFailedARM64Search
import Models.OnDialFailedARM64Nested
import Proofs.ConnTeardownARM64Equal

namespace Libp2p.OnDialFailed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem invokeTeardown (e : Boundary c s) (env : TeardownEnvironment c s)
    (h : Held c s t) (site : TeardownSite c t)
    (prev : Untouched c.a s.mem t.mem)
    (reason : t.mem.read64 (c.frame+40) = c.a.q.close.reason)
    (slot : t.mem.read64 (c.frame+48) = word (ConnTeardown.conn c.a.q.close))
    (time : t.mem.read64 c.a.now = c.a.q.close.now) :
    ∃ tr u, TeardownRun c t tr u ∧ At c s u (c.base+112) ∧
      u.mem.read64 (c.frame+48) = t.mem.read64 (c.frame+48) ∧
      closeState c c.a.q.close (initial c.a s.mem) (project c.a u.mem) := by
  obtain ⟨entry,inside⟩ := env t h.frame h.live site (funext fun x => (prev x.val x.property).symm) reason slot time
  obtain ⟨tr,u,run,⟨_,post⟩,abi,foot⟩ := ConnTeardown.ARM64.verified entry
  have bnd := ConnTeardown.ARM64.bounded entry.1.geometry run
  have out (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) : ¬(c.inner c.a.q.close).owned x :=
    fun h => no (inside x h)
  have sub (x : Word) (no : ¬c.owned x) : ¬(c.inner c.a.q.close).owned x :=
    out x (fun hx => no (hx.imp_left nestedStack))
  have data : ConnTeardown.Inputs (c.inner c.a.q.close).a t.mem.read64 := by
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
  have atEnd : At c s u c.teardownRet :=
    ⟨⟨status,frame,keep,h.saved.keep e unchanged⟩,pc.trans site.link,sp.trans site.stack⟩
  refine ⟨tr,u,⟨entry,site,run,bnd⟩,atEnd,shield e unchanged 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide),t,u,?_,site,data,post,?_,rfl⟩
  · exact funext fun x => (prev x.val x.property).symm
  · intro x hx no
    apply unchanged x
    exact fun h => h.elim (fun w => e.stackApart x (nestedStack w) hx) no


end Libp2p.OnDialFailed.ARM64
