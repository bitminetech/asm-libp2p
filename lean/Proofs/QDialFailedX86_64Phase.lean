import Proofs.QDialFailedX86_64Teardown
import Proofs.QDialFailedX86_64Release
import Proofs.QDialFailedX86_64Reason
import Requirements.QDialFailedX86_64Execution

namespace Libp2p.QDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem transition (e : Boundary rights c s) (env : Environment rights c s)
    (hit : offset c.a.q ≠ 0) (quic : masked c.a.q ≠ 0) (dial : phase c.a.q = 1)
    (h : At c s t (c.base+70)) (state : t.regs.rdi = c.a.state) (addr : t.regs.r8 = c.a.connection)
    (prev : Untouched c.a (view s.mem) (view t.mem))
    (slot : (view t.mem).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ log u, PhaseRun rights c t log u ∧ At c s u (c.base+127) ∧
      ready c s (project c.a (view u.mem)) ∧
      (view u.mem).read64 (c.frame+48) = word (offset c.a.q) := by
  obtain ⟨b,rb,hb,mb,_,b5⟩ := header e hit h state addr rfl
  have wordAt : (view t.mem).read64 c.a.connection >>> 32 = (phase c.a.q).setWidth 64 := by
    have viewEq : Unchanged (view s.mem) (view t.mem) c.a.connection 8 :=
      fun _ hx => prev _ (Args.readable e.geometry (.header hit) hx)
    rw [viewEq.whole]
    exact (initialData e).phaseWord hit quic
  rw [wordAt] at b5
  have live : active c.a.q := ⟨hit,quic,dial⟩
  obtain ⟨v,rv,hv,mv⟩ := inactiveNo e hb b5 ((dialTest _).mpr dial)
  obtain ⟨a,ra,ha,ma,a0,a1⟩ := reasonArgs e hv
  obtain ⟨d,rd,hd,ds,du,db⟩ := toReason e ha a0 a1
  have seen : Untouched c.a (view s.mem) (view d.mem) := by
    refine Untouched.trans ?_ du
    rw [ma,mv,mb]
    exact prev
  obtain ⟨w,rw',hw,mw⟩ := invokeReason e (env.reason live) hd ds seen
  obtain ⟨f,rf,hf,mf,f0,f1,f2,f3⟩ := teardownArgs e hw
  obtain ⟨g,rg,hg,site,same,apart⟩ := toTeardown e hf f0 f1 f2 f3
  have intact : Untouched c.a (view s.mem) (view f.mem) := by
    rw [mf,mw]
    exact seen.trans (fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ ⟨40,by decide,by decide,by decide,rfl⟩ y hx) hy))
  have pr := intact.trans same
  obtain ⟨connEq,reason,_,_⟩ := e.geometry.setup live
  have data : (view g.mem).read64 (c.frame+40) = c.a.q.close.reason := by
    refine (shield e apart 40 ⟨40,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view f.mem).read64 (c.frame+40) = _
    rw [mf,mw,savedHere,reason]
  have off : (view g.mem).read64 (c.frame+48) = word (offset c.a.q) := by
    refine (shield e apart 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view f.mem).read64 (c.frame+48) = _
    rw [mf,mw,savedWord e _ (c.frame+40) (c.frame+48) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    refine (shield e db 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    rw [ma,mv,mb]
    exact slot
  have now : (view g.mem).read64 c.a.now = c.a.q.close.now := by
    rw [(pr.buffer (p:=c.a.now) (n:=8) (by simp [Args.buffers])).whole]
    exact (initialData e).time live
  obtain ⟨tr,u,ru,hu,mu,post⟩ := invokeTeardown e (env.teardown live) hg site pr data (by rw [connEq,off]) now
  exact ⟨some ((d,w),g,tr,u),u,
    ⟨v,d,w,g,tr,rb.append rv,ra.append rd,rw',rf.append rg,ru,rfl⟩,hu,post,mu.trans off⟩


end Libp2p.QDialFailed.X86_64
