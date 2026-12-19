import Proofs.QClosedRISCV64Phase
import Proofs.QClosedRISCV64Restore
noncomputable section

namespace Libp2p.QClosed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem releaseSlot (e : Boundary c p s) (env : Environment c p s)
    (hit : offset c.a.q ≠ 0) (h : At c p s t (c.base+84))
    (prev : ready c p s (project c.a (view p t)))
    (slot : (view p t).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ a u, Segment c.base c.caller t (freeEvents c) a ∧ ReleaseRun c p a u ∧
      At c p s u (c.base+96) ∧ (result c p s).2 (project c.a (view p u)) := by
  obtain ⟨b,rb,hb,mb,b0,b1⟩ := releaseArgs e h
  obtain ⟨a,ra,ha,site,same,apart⟩ := toRelease e hb b0 b1
  have intact : ready c p s (project c.a (view p a)) :=
    carry (before:=ready c p s) (by rw [mb];exact prev) same
  obtain ⟨valid,atSlot,_⟩ := e.geometry.release hit
  have off : (view p a).read64 (c.frame+48) = word c.a.q.free.slot := by
    refine (shield e apart 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view p b).read64 (c.frame+48) = _
    rw [mb,slot,atSlot]
  obtain ⟨u,ru,hu,post⟩ := invokeRelease e (env.release hit) valid ha site intact
    ⟨off,(env.release hit).fields _ intact⟩
  refine ⟨a,u,rb.append ra,ru,hu,?_⟩
  unfold result reference
  rw [if_neg hit]
  exact post

theorem verified (entry : Entry c p s) :
    ∃ tr u, Execution c p s tr u ∧ Good c p s u := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,ra,ha,pa,a0,a1⟩ := enter e
  obtain ⟨b,rb,hb,mb,b0,b1,b2⟩ := searchArgs e ha a0 a1
  obtain ⟨d,rd,hd,site,same,_⟩ := toSearch e hb b0 b1 b2
  have intact : Untouched c.a (view p s) (view p d) := (show Untouched c.a (view p s) (view p b) by rw [mb];exact pa).trans same
  obtain ⟨f,rf,hf,pf,slot⟩ := invokeSearch e env.search hd site intact
  obtain ⟨g,rg,hg,mg,g4⟩ := loadOffset e hf slot
  have front : Segment c.base c.caller s (beginEvents c) d := (ra.append rb).append rd
  by_cases miss : offset c.a.q = 0
  · obtain ⟨v,rv,hv,mv⟩ := missYes e hg g4 ((offsetTest e.geometry).mpr miss)
    obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hv
    refine ⟨⟨(d,f),none,none⟩,u,⟨v,v,front,rf,rg.append rv,?_,ru⟩,⟨zero,?_⟩,abi,frame⟩
    · rw [RouteRun,if_pos miss]
      exact ⟨rfl,rfl,rfl⟩
    · change (result c p s).2 (project c.a (view p u))
      rw [mu,mv,mg]
      unfold result reference
      rw [if_pos miss]
      exact funext fun x => (pf x.val x.property).symm
  · obtain ⟨v,rv,hv,mv,v4⟩ := missNo e hg g4 (mt (offsetTest e.geometry).mp miss)
    obtain ⟨log,w,rw',hw,pw,sw⟩ := transition e env miss hv (v4.trans g4)
      (by rw [mv,mg];exact pf) (by rw [mv,mg];exact slot)
    obtain ⟨y,z,ry,rz,hz,post⟩ := releaseSlot e env miss hw pw sw
    obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hz
    refine ⟨⟨(d,f),log,some (y,z)⟩,u,⟨v,z,front,rf,rg.append rv,?_,ru⟩,⟨zero,?_⟩,abi,frame⟩
    · rw [RouteRun,if_neg miss]
      exact ⟨w,y,rw',ry,rz,rfl⟩
    · change (result c p s).2 (project c.a (view p u))
      rw [mu]
      exact post


end Libp2p.QClosed.RISCV64
