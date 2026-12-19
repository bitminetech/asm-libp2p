import Proofs.QDialFailedRISCV64Teardown
import Proofs.QDialFailedRISCV64Release
import Proofs.QDialFailedRISCV64Reason
import Requirements.QDialFailedRISCV64Execution
noncomputable section

namespace Libp2p.QDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem transition (e : Boundary c p s) (env : Environment c p s)
    (hit : offset c.a.q ≠ 0) (quic : masked c.a.q ≠ 0) (dial : phase c.a.q = 1)
    (h : At c p s t (c.base+60)) (state : t.regs.get? .x10 = some (c.a.state)) (addr : t.regs.get? .x14 = some (c.a.connection))
    (prev : Untouched c.a (view p s) (view p t))
    (slot : (view p t).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ log u, PhaseRun c p t log u ∧ At c p s u (c.base+112) ∧
      ready c p s (project c.a (view p u)) ∧
      (view p u).read64 (c.frame+48) = word (offset c.a.q) := by
  obtain ⟨b,rb,hb,mb,_,b5⟩ := header e hit h state addr rfl
  have wordAt : (view p t).read64 c.a.connection >>> 32 = (phase c.a.q).setWidth 64 := by
    have viewEq : Unchanged (view p s) (view p t) c.a.connection 8 :=
      fun _ hx => prev _ (Args.readable e.geometry (.header hit) hx)
    rw [viewEq.whole]
    exact (initialData e).phaseWord hit quic
  rw [wordAt] at b5
  have live : active c.a.q := ⟨hit,quic,dial⟩
  obtain ⟨v,rv,hv,mv⟩ := inactiveNo e hb b5 ((dialTest _).mpr dial)
  obtain ⟨a,ra,ha,ma,a0,a1⟩ := reasonArgs e hv
  obtain ⟨d,rd,hd,ds,du,db⟩ := toReason e ha a0 a1
  have seen : Untouched c.a (view p s) (view p d) := by
    refine Untouched.trans ?_ du
    rw [ma,mv,mb]
    exact prev
  obtain ⟨w,rw',hw,mw⟩ := invokeReason e (env.reason live) hd ds seen
  obtain ⟨f,rf,hf,mf,f0,f1,f2,f3⟩ := teardownArgs e hw
  obtain ⟨g,rg,hg,site,same,apart⟩ := toTeardown e hf f0 f1 f2 f3
  have intact : Untouched c.a (view p s) (view p f) := by
    rw [mf,mw]
    exact seen.trans (fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ ⟨40,by decide,by decide,by decide,rfl⟩ y hx) hy))
  have pr := intact.trans same
  obtain ⟨connEq,reason,_,_⟩ := e.geometry.setup live
  have data : (view p g).read64 (c.frame+40) = c.a.q.close.reason := by
    refine (shield e apart 40 ⟨40,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view p f).read64 (c.frame+40) = _
    rw [mf,mw,savedHere,reason]
  have off : (view p g).read64 (c.frame+48) = word (offset c.a.q) := by
    refine (shield e apart 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view p f).read64 (c.frame+48) = _
    rw [mf,mw,savedWord e _ (c.frame+40) (c.frame+48) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    refine (shield e db 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    rw [ma,mv,mb]
    exact slot
  have now : (view p g).read64 c.a.now = c.a.q.close.now := by
    rw [(pr.buffer (p:=c.a.now) (n:=8) (by simp [Args.buffers])).whole]
    exact (initialData e).time live
  obtain ⟨tr,u,ru,hu,mu,post⟩ := invokeTeardown e (env.teardown live) hg site pr data (by rw [connEq,off]) now
  exact ⟨some ((d,w),g,tr,u),u,
    ⟨v,d,w,g,tr,rb.append rv,ra.append rd,rw',rf.append rg,ru,rfl⟩,hu,post,mu.trans off⟩


end Libp2p.QDialFailed.RISCV64
