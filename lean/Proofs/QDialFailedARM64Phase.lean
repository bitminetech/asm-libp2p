import Proofs.QDialFailedARM64Teardown
import Proofs.QDialFailedARM64Release
import Proofs.QDialFailedARM64Reason
import Requirements.QDialFailedARM64Execution

namespace Libp2p.QDialFailed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem transition (e : Boundary c s) (env : Environment c s)
    (hit : offset c.a.q ≠ 0) (quic : masked c.a.q ≠ 0) (dial : phase c.a.q = 1)
    (h : At c s t (c.base+68)) (state : t.readReg64 .x0 = c.a.state) (addr : t.readReg64 .x4 = c.a.connection)
    (prev : Untouched c.a s.mem t.mem)
    (slot : t.mem.read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ log u, PhaseRun c t log u ∧ At c s u (c.base+120) ∧
      ready c s (project c.a u.mem) ∧
      u.mem.read64 (c.frame+48) = word (offset c.a.q) := by
  obtain ⟨b,rb,hb,mb,_,b5⟩ := header e hit h state addr rfl
  have wordAt : t.mem.read64 c.a.connection >>> 32 = (phase c.a.q).setWidth 64 := by
    have viewEq : Unchanged s.mem t.mem c.a.connection 8 :=
      fun _ hx => prev _ (Args.readable e.geometry (.header hit) hx)
    rw [viewEq.whole]
    exact (initialData e).phaseWord hit quic
  rw [wordAt] at b5
  have live : active c.a.q := ⟨hit,quic,dial⟩
  obtain ⟨v,rv,hv,mv⟩ := inactiveNo e hb b5 ((dialTest _).mpr dial)
  obtain ⟨a,ra,ha,ma,a0,a1⟩ := reasonArgs e hv
  obtain ⟨d,rd,hd,ds,du,db⟩ := toReason e ha a0 a1
  have seen : Untouched c.a s.mem d.mem := by
    refine Untouched.trans ?_ du
    rw [ma,mv,mb]
    exact prev
  obtain ⟨w,rw',hw,mw⟩ := invokeReason e (env.reason live) hd ds seen
  obtain ⟨f,rf,hf,mf,f0,f1,f2,f3⟩ := teardownArgs e hw
  obtain ⟨g,rg,hg,site,same,apart⟩ := toTeardown e hf f0 f1 f2 f3
  have intact : Untouched c.a s.mem f.mem := by
    rw [mf,mw]
    exact seen.trans (fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ ⟨40,by decide,by decide,by decide,rfl⟩ y hx) hy))
  have pr := intact.trans same
  obtain ⟨connEq,reason,_,_⟩ := e.geometry.setup live
  have data : g.mem.read64 (c.frame+40) = c.a.q.close.reason := by
    refine (shield e apart 40 ⟨40,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change f.mem.read64 (c.frame+40) = _
    rw [mf,mw,savedHere,reason]
  have off : g.mem.read64 (c.frame+48) = word (offset c.a.q) := by
    refine (shield e apart 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change f.mem.read64 (c.frame+48) = _
    rw [mf,mw,savedWord e _ (c.frame+40) (c.frame+48) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    refine (shield e db 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    rw [ma,mv,mb]
    exact slot
  have now : g.mem.read64 c.a.now = c.a.q.close.now := by
    rw [(pr.buffer (p:=c.a.now) (n:=8) (by simp [Args.buffers])).whole]
    exact (initialData e).time live
  obtain ⟨tr,u,ru,hu,mu,post⟩ := invokeTeardown e (env.teardown live) hg site pr data (by rw [connEq,off]) now
  exact ⟨some ((d,w),g,tr,u),u,
    ⟨v,d,w,g,tr,rb.append rv,ra.append rd,rw',rf.append rg,ru,rfl⟩,hu,post,mu.trans off⟩


end Libp2p.QDialFailed.ARM64
