import Proofs.OnDialFailedX86_64Phase
import Proofs.OnDialFailedX86_64Restore

namespace Libp2p.OnDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem releaseSlot (e : Boundary rights c s) (env : Environment rights c s)
    (hit : offset c.a.q ≠ 0) (tcp : masked c.a.q = 0) (validPhase : phase c.a.q = 7 ∨ phase c.a.q = 1)
    (h : At c s t (c.base+116))
    (prev : ready c s (project c.a (view t.mem)))
    (slot : (view t.mem).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ a u, Segment rights c.base t (freeEvents c) a ∧ ReleaseRun rights c a u ∧
      At c s u (c.base+131) ∧ (result c s).2 (project c.a (view u.mem)) := by
  obtain ⟨b,rb,hb,mb,b0,b1⟩ := releaseArgs e h
  obtain ⟨a,ra,ha,site,same,apart⟩ := toRelease e hb b0 b1
  have intact : ready c s (project c.a (view a.mem)) :=
    carry (before:=ready c s) (by rw [mb];exact prev) same
  obtain ⟨valid,atSlot,_⟩ := e.geometry.release hit tcp validPhase
  have off : (view a.mem).read64 (c.frame+48) = word c.a.q.free.slot := by
    refine (shield e apart 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view b.mem).read64 (c.frame+48) = _
    rw [mb,slot,atSlot]
  obtain ⟨u,ru,hu,post⟩ := invokeRelease e (env.release hit tcp validPhase) valid ha site intact
    ⟨off,(env.release hit tcp validPhase).fields _ intact⟩
  refine ⟨a,u,rb.append ra,ru,hu,?_⟩
  unfold result reference
  rw [if_neg (show ¬(offset c.a.q = 0 ∨ masked c.a.q ≠ 0 ∨ (phase c.a.q ≠ 7 ∧ phase c.a.q ≠ 1)) from
    not_or.mpr ⟨hit,not_or.mpr ⟨fun bad => bad tcp,fun bad => (not_or.mpr bad) validPhase⟩⟩)]
  exact post

theorem skipPhase (e : Boundary rights c s) (hit : offset c.a.q ≠ 0) (tcp : masked c.a.q = 0)
    (wrong : phase c.a.q ≠ 7 ∧ phase c.a.q ≠ 1)
    (h : At c s t (c.base+65)) (state : t.regs.rdi = c.a.state) (addr : t.regs.r8 = c.a.connection)
    (prev : Untouched c.a (view s.mem) (view t.mem)) :
    ∃ u, Segment rights c.base t (phaseEvents c ++ inactiveEvents c) u ∧ At c s u (c.base+131) ∧
      (view u.mem) = (view t.mem) := by
  obtain ⟨b,rb,hb,mb,_,b5⟩ := header e hit h state addr rfl
  have wordAt : (view t.mem).read64 c.a.connection >>> 32 = (phase c.a.q).setWidth 64 := by
    have viewEq : Unchanged (view s.mem) (view t.mem) c.a.connection 8 :=
      fun _ hx => prev _ (Args.readable e.geometry (.header hit) hx)
    rw [viewEq.whole]
    exact (initialData e).phaseWord hit tcp
  rw [wordAt] at b5
  obtain ⟨d,rd,hd,md,_,d5⟩ := closingNo e hb b5 (mt (phaseTest _).mp wrong.1)
  obtain ⟨u,ru,hu,mu⟩ := inactiveYes e hd (d5.trans b5) (mt (dialTest _).mp wrong.2)
  exact ⟨u,(rb.append rd).append ru,hu,mu.trans (md.trans mb)⟩

theorem verified (entry : Entry rights c s) :
    ∃ tr u, Execution rights c s tr u ∧ Good c s u := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,ra,ha,pa,a0,a1⟩ := enter e
  obtain ⟨b,rb,hb,mb,b0,b1,b2⟩ := searchArgs e ha a0 a1
  obtain ⟨d,rd,hd,site,same,_⟩ := toSearch e hb b0 b1 b2
  have intact : Untouched c.a (view s.mem) (view d.mem) := (show Untouched c.a (view s.mem) (view b.mem) by rw [mb];exact pa).trans same
  obtain ⟨f,rf,hf,pf,slot⟩ := invokeSearch e env.search hd site intact
  obtain ⟨g,rg,hg,mg,g4⟩ := loadOffset e hf slot
  have front : Segment rights c.base s (beginEvents c) d := (ra.append rb).append rd
  by_cases miss : offset c.a.q = 0
  · obtain ⟨v,rv,hv,mv⟩ := missYes e hg g4 ((offsetTest e.geometry).mpr miss)
    obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hv
    refine ⟨⟨(d,f),none,none⟩,u,⟨v,v,front,rf,?_,?_,ru⟩,⟨zero,?_⟩,abi,frame⟩
    · rw [testEvents,if_pos miss]
      exact rg.append rv
    · rw [RouteRun,if_pos (Or.inl miss)]
      exact ⟨rfl,rfl,rfl⟩
    · change (result c s).2 (project c.a (view u.mem))
      rw [mu,mv,mg]
      unfold result reference
      rw [if_pos (Or.inl miss)]
      exact funext fun x => (pf x.val x.property).symm
  · obtain ⟨v,rv,hv,mv,v4⟩ := missNo e hg g4 (mt (offsetTest e.geometry).mp miss)
    obtain ⟨j,rj,hj,mj,j0,j4⟩ := connection e hv (v4.trans g4)
    obtain ⟨l,rl,hl,ml,l0,l4,l6⟩ := flagWord e miss hj j0 j4 rfl
    have field : (view j.mem).read64 (c.a.connection+8) = c.a.q.lookup.flags := by
      have sameField : Unchanged (view s.mem) (view f.mem) (c.a.connection+8) 8 :=
        fun _ hx => pf _ (Args.readable e.geometry (.flags miss) hx)
      rw [mj,mv,mg,sameField.whole]
      exact (initialData e).flags miss
    rw [field] at l6
    by_cases tcp : masked c.a.q = 0
    · obtain ⟨n,rn,hn,mn,n0,n4⟩ := transportNo e hl l6 tcp
      by_cases wrong : phase c.a.q ≠ 7 ∧ phase c.a.q ≠ 1
      · obtain ⟨w,rw',hw,mw⟩ := skipPhase e miss tcp wrong hn (n0.trans l0) (n4.trans l4)
          (by rw [mn,ml,mj,mv,mg];exact pf)
        obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hw
        refine ⟨⟨(d,f),none,none⟩,u,⟨n,w,front,rf,?_,?_,ru⟩,⟨zero,?_⟩,abi,frame⟩
        · rw [testEvents,if_neg miss]
          exact (rg.append rv).append ((rj.append rl).append rn)
        · rw [RouteRun,if_neg (not_or.mpr ⟨miss,fun bad => bad tcp⟩),if_pos wrong]
          exact ⟨rw',rfl,rfl⟩
        · change (result c s).2 (project c.a (view u.mem))
          rw [mu,mw,mn,ml,mj,mv,mg]
          unfold result reference
          rw [if_pos (Or.inr (Or.inr wrong))]
          exact funext fun x => (pf x.val x.property).symm
      have validPhase : phase c.a.q = 7 ∨ phase c.a.q = 1 := by
        by_contra bad
        exact wrong (not_or.mp bad)
      obtain ⟨log,w,rw',hw,pw,sw⟩ := transition e env miss tcp validPhase hn (n0.trans l0) (n4.trans l4)
        (by rw [mn,ml,mj,mv,mg];exact pf) (by rw [mn,ml,mj,mv,mg];exact slot)
      obtain ⟨y,z,ry,rz,hz,post⟩ := releaseSlot e env miss tcp validPhase hw pw sw
      obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hz
      refine ⟨⟨(d,f),log,some (y,z)⟩,u,⟨n,z,front,rf,?_,?_,ru⟩,⟨zero,?_⟩,abi,frame⟩
      · rw [testEvents,if_neg miss]
        exact (rg.append rv).append ((rj.append rl).append rn)
      · rw [RouteRun,if_neg (not_or.mpr ⟨miss,fun bad => bad tcp⟩),if_neg (fun bad => (not_or.mpr bad) validPhase)]
        exact ⟨w,y,rw',ry,rz,rfl⟩
      · change (result c s).2 (project c.a (view u.mem))
        rw [mu]
        exact post
    · obtain ⟨n,rn,hn,mn⟩ := transportYes e hl l6 tcp
      obtain ⟨u,ru,abi,zero,frame,mu⟩ := finish e hn
      refine ⟨⟨(d,f),none,none⟩,u,⟨n,n,front,rf,?_,?_,ru⟩,⟨zero,?_⟩,abi,frame⟩
      · rw [testEvents,if_neg miss]
        exact (rg.append rv).append ((rj.append rl).append rn)
      · rw [RouteRun,if_pos (Or.inr tcp)]
        exact ⟨rfl,rfl,rfl⟩
      · change (result c s).2 (project c.a (view u.mem))
        rw [mu,mn,ml,mj,mv,mg]
        unfold result reference
        rw [if_pos (Or.inr (Or.inl tcp))]
        exact funext fun x => (pf x.val x.property).symm


end Libp2p.OnDialFailed.X86_64
