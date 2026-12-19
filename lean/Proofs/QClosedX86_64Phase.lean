import Proofs.QClosedX86_64Teardown
import Proofs.QClosedX86_64Release
import Requirements.QClosedX86_64Execution

namespace Libp2p.QClosed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem transition (e : Boundary rights c s) (env : Environment rights c s)
    (hit : offset c.a.q ≠ 0) (h : At c s t (c.base+40)) (addr : t.regs.r8 = word (offset c.a.q))
    (prev : Untouched c.a (view s.mem) (view t.mem))
    (slot : (view t.mem).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ log u, PhaseRun rights c t log u ∧ At c s u (c.base+93) ∧
      ready c s (project c.a (view u.mem)) ∧
      (view u.mem).read64 (c.frame+48) = word (offset c.a.q) := by
  obtain ⟨a,ra,ha,ma,a0,a4⟩ := connection e h addr
  obtain ⟨b,rb,hb,mb,b0,b5⟩ := header e hit ha a0 a4 rfl
  have wordAt : (view a.mem).read64 c.a.connection >>> 32 = (phase c.a.q).setWidth 64 := by
    have viewEq : Unchanged (view s.mem) (view t.mem) c.a.connection 8 :=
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
  have intact : Untouched c.a (view s.mem) (view f.mem) := by
    rw [mf,md,mb,ma]
    exact prev.trans (fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ ⟨40,by decide,by decide,by decide,rfl⟩ y hx) hy))
  have pr := intact.trans same
  obtain ⟨connEq,reason,_,_⟩ := e.geometry.setup live
  have data : (view g.mem).read64 (c.frame+40) = c.a.q.close.reason := by
    refine (shield e apart 40 ⟨40,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view f.mem).read64 (c.frame+40) = _
    rw [mf,savedHere,reason]
    rfl
  have off : (view g.mem).read64 (c.frame+48) = word (offset c.a.q) := by
    refine (shield e apart 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view f.mem).read64 (c.frame+48) = _
    rw [mf,savedWord e _ (c.frame+40) (c.frame+48) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),md,mb,ma,slot]
  have now : (view g.mem).read64 c.a.now = c.a.q.close.now := by
    rw [(pr.buffer (p:=c.a.now) (n:=8) (by simp [Args.buffers])).whole]
    exact (initialData e).time live
  obtain ⟨tr,u,ru,hu,mu,post⟩ := invokeTeardown e (env.teardown live) hg site pr data (by rw [connEq,off]) now
  refine ⟨some (g,tr,u),u,?_,hu,?_,mu.trans off⟩
  · rw [PhaseRun,if_neg closing]
    exact ⟨d,g,tr,(ra.append rb).append rd,rf.append rg,ru,rfl⟩
  · rw [ready,if_neg closing]
    exact post


end Libp2p.QClosed.X86_64
