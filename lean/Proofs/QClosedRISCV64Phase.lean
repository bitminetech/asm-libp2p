import Proofs.QClosedRISCV64Teardown
import Proofs.QClosedRISCV64Release
import Requirements.QClosedRISCV64Execution
noncomputable section

namespace Libp2p.QClosed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem transition (e : Boundary c p s) (env : Environment c p s)
    (hit : offset c.a.q ≠ 0) (h : At c p s t (c.base+36)) (addr : t.regs.get? .x14 = some (word (offset c.a.q)))
    (prev : Untouched c.a (view p s) (view p t))
    (slot : (view p t).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ log u, PhaseRun c p t log u ∧ At c p s u (c.base+84) ∧
      ready c p s (project c.a (view p u)) ∧
      (view p u).read64 (c.frame+48) = word (offset c.a.q) := by
  obtain ⟨a,ra,ha,ma,a0,a4⟩ := connection e h addr
  obtain ⟨b,rb,hb,mb,b0,b5⟩ := header e hit ha a0 a4 rfl
  have wordAt : (view p a).read64 c.a.connection >>> 32 = (phase c.a.q).setWidth 64 := by
    have viewEq : Unchanged (view p s) (view p t) c.a.connection 8 :=
      fun _ hx => prev _ (Args.readable e.geometry (.header hit) hx)
    rw [ma,viewEq.whole]
    exact (initialData e).phaseWord hit
  rw [wordAt] at b5
  by_cases closing : phase c.a.q = 7
  · obtain ⟨u,ru,hu,mu⟩ := closingYes e hb b5 ((phaseTest _).mpr closing)
    refine ⟨none,u,?_,hu,?_,?_⟩
    · rw [PhaseRun,if_pos closing]
      exact ⟨(ra.append rb).append ru,rfl⟩
    · rw [ready,if_pos closing,mu,mb,ma]
      exact funext fun x => (prev x.val x.property).symm
    · rw [mu,mb,ma,slot]
  have live : active c.a.q := ⟨hit,closing⟩
  obtain ⟨d,rd,hd,md,d0⟩ := closingNo e hb b5 (mt (phaseTest _).mp closing)
  obtain ⟨f,rf,hf,mf,f0,f1,f2,f3⟩ := teardownArgs e hd (d0.trans b0)
  obtain ⟨g,rg,hg,site,same,apart⟩ := toTeardown e hf f0 f1 f2 f3
  have intact : Untouched c.a (view p s) (view p f) := by
    rw [mf,md,mb,ma]
    exact prev.trans (fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ ⟨40,by decide,by decide,by decide,rfl⟩ y hx) hy))
  have pr := intact.trans same
  obtain ⟨connEq,reason,_,_⟩ := e.geometry.setup live
  have data : (view p g).read64 (c.frame+40) = c.a.q.close.reason := by
    refine (shield e apart 40 ⟨40,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view p f).read64 (c.frame+40) = _
    rw [mf,savedHere,reason]
    rfl
  have off : (view p g).read64 (c.frame+48) = word (offset c.a.q) := by
    refine (shield e apart 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view p f).read64 (c.frame+48) = _
    rw [mf,savedWord e _ (c.frame+40) (c.frame+48) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),md,mb,ma,slot]
  have now : (view p g).read64 c.a.now = c.a.q.close.now := by
    rw [(pr.buffer (p:=c.a.now) (n:=8) (by simp [Args.buffers])).whole]
    exact (initialData e).time live
  obtain ⟨tr,u,ru,hu,mu,post⟩ := invokeTeardown e (env.teardown live) hg site pr data (by rw [connEq,off]) now
  refine ⟨some (g,tr,u),u,?_,hu,?_,mu.trans off⟩
  · rw [PhaseRun,if_neg closing]
    exact ⟨d,g,tr,(ra.append rb).append rd,rf.append rg,ru,rfl⟩
  · rw [ready,if_neg closing]
    exact post


end Libp2p.QClosed.RISCV64
