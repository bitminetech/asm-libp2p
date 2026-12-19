import Proofs.OnClosedRISCV64Phase
import Proofs.OnClosedRISCV64Restore
noncomputable section

namespace Libp2p.OnClosed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem releaseSlot (e : Boundary c p s) (env : Environment c p s)
    (hit : offset c.a.q ≠ 0) (tcp : masked c.a.q = 0) (h : At c p s t (c.base+96))
    (prev : ready c p s (project c.a (view p t)))
    (slot : (view p t).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ a u, Segment c.base c.caller t (freeEvents c) a ∧ ReleaseRun c p a u ∧
      At c p s u (c.base+108) ∧ (result c p s).2 (project c.a (view p u)) := by
  obtain ⟨b,rb,hb,mb,b0,b1⟩ := releaseArgs e h
  obtain ⟨a,ra,ha,site,same,apart⟩ := toRelease e hb b0 b1
  have intact : ready c p s (project c.a (view p a)) :=
    carry (before:=ready c p s) (by rw [mb];exact prev) same
  obtain ⟨valid,atSlot,_⟩ := e.geometry.release hit tcp
  have off : (view p a).read64 (c.frame+48) = word c.a.q.free.slot := by
    refine (shield e apart 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view p b).read64 (c.frame+48) = _
    rw [mb,slot,atSlot]
  obtain ⟨u,ru,hu,post⟩ := invokeRelease e (env.release hit tcp) valid ha site intact
    ⟨off,(env.release hit tcp).fields _ intact⟩
  refine ⟨a,u,rb.append ra,ru,hu,?_⟩
  unfold result reference
  rw [if_neg (show ¬(offset c.a.q = 0 ∨ masked c.a.q ≠ 0) from not_or.mpr ⟨hit,fun bad => bad tcp⟩)]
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
    refine ⟨⟨(d,f),none,none⟩,u,⟨v,v,front,rf,?_,?_,ru⟩,⟨zero,?_⟩,abi,frame⟩
    · rw [testEvents,if_pos miss]
      exact rg.append rv
    · rw [RouteRun,if_pos (Or.inl miss)]
      exact ⟨rfl,rfl,rfl⟩
    · change (result c p s).2 (project c.a (view p u))
      rw [mu,mv,mg]
      unfold result reference
      rw [if_pos (Or.inl miss)]
      exact funext fun x => (pf x.val x.property).symm
  · obtain ⟨v,rv,hv,mv,v4⟩ := missNo e hg g4 (mt (offsetTest e.geometry).mp miss)
    obtain ⟨j,rj,hj,mj,j0,j4⟩ := connection e hv (v4.trans g4)
    obtain ⟨l,rl,hl,ml,l0,l4,l6⟩ := flagWord e miss hj j0 j4 rfl
    have field : (view p j).read64 (c.a.connection+8) = c.a.q.lookup.flags := by
      have sameField : Unchanged (view p s) (view p f) (c.a.connection+8) 8 :=
        fun _ hx => pf _ (Args.readable e.geometry (.flags miss) hx)
      rw [mj,mv,mg,sameField.whole]
      exact (initialData e).flags miss
    rw [field] at l6
    by_cases tcp : masked c.a.q = 0
    · obtain ⟨n,rn,hn,mn,n0,n4⟩ := transportNo e hl l6 tcp
      obtain ⟨log,w,rw',hw,pw,sw⟩ := transition e env miss tcp hn (n0.trans l0) (n4.trans l4)
        (by rw [mn,ml,mj,mv,mg];exact pf) (by rw [mn,ml,mj,mv,mg];exact slot)
      obtain ⟨y,z,ry,rz,hz,post⟩ := releaseSlot e env miss tcp hw pw sw
      obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hz
      refine ⟨⟨(d,f),log,some (y,z)⟩,u,⟨n,z,front,rf,?_,?_,ru⟩,⟨zero,?_⟩,abi,frame⟩
      · rw [testEvents,if_neg miss]
        exact (rg.append rv).append ((rj.append rl).append rn)
      · rw [RouteRun,if_neg (not_or.mpr ⟨miss,fun bad => bad tcp⟩)]
        exact ⟨w,y,rw',ry,rz,rfl⟩
      · change (result c p s).2 (project c.a (view p u))
        rw [mu]
        exact post
    · obtain ⟨n,rn,hn,mn⟩ := transportYes e hl l6 tcp
      obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hn
      refine ⟨⟨(d,f),none,none⟩,u,⟨n,n,front,rf,?_,?_,ru⟩,⟨zero,?_⟩,abi,frame⟩
      · rw [testEvents,if_neg miss]
        exact (rg.append rv).append ((rj.append rl).append rn)
      · rw [RouteRun,if_pos (Or.inr tcp)]
        exact ⟨rfl,rfl,rfl⟩
      · change (result c p s).2 (project c.a (view p u))
        rw [mu,mn,ml,mj,mv,mg]
        unfold result reference
        rw [if_pos (Or.inr tcp)]
        exact funext fun x => (pf x.val x.property).symm


end Libp2p.OnClosed.RISCV64
