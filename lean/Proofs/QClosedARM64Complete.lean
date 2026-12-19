import Proofs.QClosedARM64Phase
import Proofs.QClosedARM64Restore

namespace Libp2p.QClosed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem releaseSlot (e : Boundary c s) (env : Environment c s)
    (hit : offset c.a.q ≠ 0) (h : At c s t (c.base+88))
    (prev : ready c s (project c.a t.mem))
    (slot : t.mem.read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ a u, Segment c.base t (freeEvents c) a ∧ ReleaseRun c a u ∧
      At c s u (c.base+100) ∧ (result c s).2 (project c.a u.mem) := by
  obtain ⟨b,rb,hb,mb,b0,b1⟩ := releaseArgs e h
  obtain ⟨a,ra,ha,site,same,apart⟩ := toRelease e hb b0 b1
  have intact : ready c s (project c.a a.mem) :=
    carry (before:=ready c s) (by rw [mb];exact prev) same
  obtain ⟨valid,atSlot,_⟩ := e.geometry.release hit
  have off : a.mem.read64 (c.frame+48) = word c.a.q.free.slot := by
    refine (shield e apart 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change b.mem.read64 (c.frame+48) = _
    rw [mb,slot,atSlot]
  obtain ⟨u,ru,hu,post⟩ := invokeRelease e (env.release hit) valid ha site intact
    ⟨off,(env.release hit).fields _ intact⟩
  refine ⟨a,u,rb.append ra,ru,hu,?_⟩
  unfold result reference
  rw [if_neg hit]
  exact post

theorem verified (entry : Entry c s) :
    ∃ tr u, Execution c s tr u ∧ Good c s u := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,ra,ha,pa,a0,a1⟩ := enter e
  obtain ⟨b,rb,hb,mb,b0,b1,b2⟩ := searchArgs e ha a0 a1
  obtain ⟨d,rd,hd,site,same,_⟩ := toSearch e hb b0 b1 b2
  have intact : Untouched c.a s.mem d.mem := (show Untouched c.a s.mem b.mem by rw [mb];exact pa).trans same
  obtain ⟨f,rf,hf,pf,slot⟩ := invokeSearch e env.search hd site intact
  obtain ⟨g,rg,hg,mg,g4⟩ := loadOffset e hf slot
  have front : Segment c.base s (beginEvents c) d := (ra.append rb).append rd
  by_cases miss : offset c.a.q = 0
  · obtain ⟨v,rv,hv,mv⟩ := missYes e hg g4 ((offsetTest e.geometry).mpr miss)
    obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hv
    refine ⟨⟨(d,f),none,none⟩,u,⟨v,v,front,rf,rg.append rv,?_,ru⟩,⟨zero,?_⟩,abi,frame⟩
    · rw [RouteRun,if_pos miss]
      exact ⟨rfl,rfl,rfl⟩
    · change (result c s).2 (project c.a u.mem)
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
    · change (result c s).2 (project c.a u.mem)
      rw [mu]
      exact post


end Libp2p.QClosed.ARM64
