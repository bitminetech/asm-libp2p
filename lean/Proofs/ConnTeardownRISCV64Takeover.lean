import Proofs.ConnTeardownRISCV64UpCall
import Proofs.ConnTeardownRISCV64Factor
import Proofs.ConnTeardownRISCV64Handoff
import Proofs.ConnTeardownRISCV64Branch4
import Proofs.ConnTeardownRISCV64SearchCall
import Proofs.ConnTeardownRISCV64Peers
import Proofs.ConnTeardownRISCV64Seek
import Proofs.ConnTeardownRISCV64Choice
import Proofs.ConnTeardownRISCV64Branch2
import Models.ConnTeardownRISCV64Lookup
import Proofs.ConnTeardownPrimary
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}

private theorem scratchRead (e : Boundary c p s) (m : Arm64.Memory) (w : c.a.editWord x) (v : Word) :
    (m.write64 x v).read64 (c.frame+64) = m.read64 (c.frame+64) := by
  exact (keepStore m v (p:=x) (x:=c.frame+64) (n:=8) (fun y hx hy => e.stackApart y
    (e.slot _ ⟨64,by decide,by decide,by decide,rfl⟩ y hy)
    (Args.writesData (Args.edit e.geometry w hx)))).whole

theorem takeOver (e : Boundary c p s) (env : RestartEnvironment c p s before)
    (main : primary c.a.q) (hit : alternate c.a.q ≠ 0)
    (h : At c p s t (c.base+452)) (prev : before (project c.a m))
    (tr : Tracked c.a c.frame m (view p t) (heldQuery c.a)) :
    ∃ a b u, Segment c.base c.caller t (selectEvents c ++ takeoverEvents c) a ∧ RestartRun c p a b ∧
      Segment c.base c.caller b (afterUpEvents c) u ∧ At c p s u (c.base+776) ∧
      upState c p c.a.q.up (handed c before) (project c.a (view p u)) := by
  obtain ⟨v,rv,hv,mv,v3⟩ := answer e h (tr.read 80 _ rfl)
  obtain ⟨w,rw,hw,mw,w3⟩ := noOtherNo e hv v3 (mt (altTest e.geometry).mp hit)
  have tw := Tracked.move tr (mw.trans mv)
  obtain ⟨d,rd,hd,md,d0,d3,d4,d6⟩ := replacement e hw (w3.trans v3)
    (tw.read 56 _ rfl) (env.table _ (carry prev tw.1))
  obtain ⟨f,rf,hf,mf,f0,f3,f4,f5,f6⟩ := scaleConstant e hd d0 d3 d4 d6
  obtain ⟨g,rg,hg,mg,g0,g3,g4,g6⟩ := scaleIndex e hf f0 f3 f4 f5 f6
  have tg := Tracked.move tw (mg.trans (mf.trans md))
  obtain ⟨j,rj,hj,mj,j0,j3,j4⟩ := commitIndex e main.1 hg g0 g3 g4
    (g6.trans (congrArg some (takeoverIndex c.a.q hit e.geometry.layout)))
  have pj : indexed c before (project c.a (view p j)) :=
    ⟨_,carry prev tg.1,congrArg (project c.a) mj.symm⟩
  have flags := env.flags _ pj
  obtain ⟨k,rk,hk,mk,k0,k3,k4,k6⟩ := directionBits e main.1 hit hj j0
    (j3.trans (congrArg some (BitVec.add_comm _ _))) j4 flags.1 flags.2
  have pk : indexed c before (project c.a (view p k)) := by rw [mk]; exact pj
  obtain ⟨l,rl,hl,ml,l0,l3,l4⟩ := commitFlags e main.1 hk k0 k3 k4 k6
  have pl : directed c before (project c.a (view p l)) := ⟨_,pk,congrArg (project c.a) ml.symm⟩
  obtain ⟨o,ro,ho,mo,o0,o3,o4⟩ := addressLo e main.1 hit hl l0 l3 l4 (env.low _ pl)
  have po : lowPart c before (project c.a (view p o)) := ⟨_,pl,congrArg (project c.a) mo.symm⟩
  obtain ⟨r,rr,hr,mr,r0,r3,r4⟩ := addressHi e main.1 hit ho o0 o3 o4 (env.high _ po)
  have pr : highPart c before (project c.a (view p r)) := ⟨_,po,congrArg (project c.a) mr.symm⟩
  obtain ⟨y,ry,hy,my,y0⟩ := addressFamily e main.1 hit hr r0 r3 r4 (env.family _ pr)
  have py : handed c before (project c.a (view p y)) := ⟨_,pr,congrArg (project c.a) my.symm⟩
  obtain ⟨z,rz,hz,mz,z0,z1⟩ := restartArgs e hy y0
  obtain ⟨a,ra,ha,site,same,apart⟩ := toRestart e hz z0 z1
  have pa := carry py (m:=(view p y)) (n:=(view p a)) (by rw [←mz]; exact same)
  obtain ⟨valid,ix,pe,own,connEq,_⟩ := e.geometry.up main hit
  obtain ⟨peers,width,ring,table,v12,v13⟩ := env.fields _ pa
  have indexRead : (view p a).read64 (c.frame+64) = c.a.q.peer := by
    refine (shield e apart 64 ⟨64,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    rw [mz,my,mr,mo,ml,mk,mj]
    refine (scratchRead e _ (.peerField main.1 112 (by decide) (by decide)) _).trans ?_
    refine (scratchRead e _ (.peerField main.1 104 (by decide) (by decide)) _).trans ?_
    refine (scratchRead e _ (.peerField main.1 96 (by decide) (by decide)) _).trans ?_
    refine (scratchRead e _ (.peerField main.1 72 (by decide) (by decide)) _).trans ?_
    refine (scratchRead e _ (.peerField main.1 8 (by decide) (by decide)) _).trans ?_
    exact tg.read 64 _ rfl
  have primaryRead : (view p a).read64 (c.a.peer+8) = word (newIndex c.a.q) := by
    have keep : Unchanged (view p z) (view p a) (c.a.peer+8) 8 :=
      fun x hx => same _ (Args.readable e.geometry (.peerField main.1 8 (by decide) (by decide)) hx)
    rw [keep.whole,mz,my,mr,mo,ml,mk,mj]
    refine (keepStore _ _ (separateOffsets (i:=112) (j:=8) (m:=8) (n:=8) c.a.peer (by decide) (by decide) (by decide))).whole.trans ?_
    refine (keepStore _ _ (separateOffsets (i:=104) (j:=8) (m:=8) (n:=8) c.a.peer (by decide) (by decide) (by decide))).whole.trans ?_
    refine (keepStore _ _ (separateOffsets (i:=96) (j:=8) (m:=8) (n:=8) c.a.peer (by decide) (by decide) (by decide))).whole.trans ?_
    refine (keepStore _ _ (separateOffsets (i:=72) (j:=8) (m:=8) (n:=8) c.a.peer (by decide) (by decide) (by decide))).whole.trans ?_
    exact RandomBlock.store_load _ _ _
  have inputs : GossipPeerUp.Inputs (view p a).read64 c.a.state (c.frame+64) c.a.q.up := by
    refine ⟨?_,?_,width,ring,?_,?_,v12,v13⟩
    · rw [ix,indexRead]; change c.a.q.peer = BitVec.ofNat 64 c.a.q.peer.toNat; simp
    · rw [pe]; exact peers
    · rw [own,GossipPeerUp.peer,pe,ix]; exact primaryRead
    · rw [connEq]; exact table
  obtain ⟨b,rb,hb,pb⟩ := invokeUp e env ha site pa valid inputs
  obtain ⟨u,ru,hu,mu⟩ := afterUpYes e hb
  refine ⟨a,b,u,(rv.append rw).append ((((((((((rd.append rf).append rg).append rj).append rk).append rl).append ro).append rr).append ry).append rz).append ra),rb,ru,hu,?_⟩
  rw [mu]
  exact pb

end Libp2p.ConnTeardown.RISCV64
