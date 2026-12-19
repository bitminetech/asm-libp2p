import Proofs.ConnTeardownRISCV64DownCall
import Proofs.ConnTeardownRISCV64Notify
import Proofs.ConnTeardownRISCV64Fields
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

theorem departPeer (e : Boundary c p s) (env : DepartEnvironment c p s before)
    (main : primary c.a.q) (gone : alternate c.a.q = 0)
    (h : At c p s t (c.base+452)) (prev : before (project c.a m))
    (tr : Tracked c.a c.frame m (view p t) (heldQuery c.a)) :
    ∃ a b u, Segment c.base c.caller t (selectEvents c ++ leaveEvents c) a ∧ DepartRun c p a b ∧
      Segment c.base c.caller b (afterDownEvents c) u ∧ At c p s u (c.base+776) ∧
      downState c p c.a.q.down before (project c.a (view p u)) := by
  obtain ⟨v,rv,hv,mv,v3⟩ := answer e h (tr.read 80 _ rfl)
  obtain ⟨w,rw,hw,mw⟩ := noOtherYes e hv v3 ((altTest e.geometry).mpr gone)
  have tw := Tracked.move tr (mw.trans mv)
  obtain ⟨d,rd,hd,md,d0,d3⟩ := departure e hw (env.count _ (carry prev tw.1))
  have td := Tracked.move (remember e (remember e tw 72 (c.a.q.now) (by decide) (by decide) (by decide)) 80 (word c.a.q.down.departure.rows.length) (by decide) (by decide) (by decide)) md
  obtain ⟨f,rf,hf,mf,f0,f3⟩ := column e hd d0 d3 (td.read 64 _ rfl) rfl
  have tf := Tracked.move td mf
  have cellEq := env.row _ (carry prev td.1)
  obtain ⟨g,rg,hg,mg,g0⟩ := downFields e hf f0 (f3.trans (congrArg some (cellEq))) (env.topics _ (carry prev tf.1))
  have tg := Tracked.move (remember e (remember e tf 88 (word c.a.q.down.departure.cellOffset) (by decide) (by decide) (by decide)) 96 (word c.a.q.down.departure.topicOffset) (by decide) (by decide) (by decide)) mg
  obtain ⟨j,rj,hj,mj,j0⟩ := peerField e hg g0 (tg.read 56 _ rfl)
  obtain ⟨peerEq,timeEq,_,offsetEq,_⟩ := e.geometry.down main gone
  have peerOff : c.a.peer - c.a.state = word c.a.q.down.peerOffset := by
    rw [offsetEq,Args.peer,BitVec.add_comm,BitVec.add_sub_cancel]
  rw [peerOff] at mj
  have tj := Tracked.move (remember e tg 104 (word c.a.q.down.peerOffset) (by decide) (by decide) (by decide)) mj
  obtain ⟨z,rz,hz,mz,z0,z1,z2⟩ := departArgs e hj j0
  have tz := Tracked.move tj mz
  obtain ⟨a,ra,ha,site,same,apart⟩ := toDepart e hz z0 z1 z2
  have pa := carry prev (tz.1.trans same)
  obtain ⟨score,header,prom,rows,retain,slot,len,list⟩ := env.fields _ pa
  have w64 := (shield e apart 64 ⟨64,by decide,by decide,by decide,rfl⟩ (by decide)).trans
    (tz.read 64 (c.a.q.peer) rfl)
  have w72 := (shield e apart 72 ⟨72,by decide,by decide,by decide,rfl⟩ (by decide)).trans
    (tz.read 72 (c.a.q.now) rfl)
  have w80 := (shield e apart 80 ⟨80,by decide,by decide,by decide,rfl⟩ (by decide)).trans
    (tz.read 80 (word c.a.q.down.departure.rows.length) rfl)
  have w88 := (shield e apart 88 ⟨88,by decide,by decide,by decide,rfl⟩ (by decide)).trans
    (tz.read 88 (word c.a.q.down.departure.cellOffset) rfl)
  have w96 := (shield e apart 96 ⟨96,by decide,by decide,by decide,rfl⟩ (by decide)).trans
    (tz.read 96 (word c.a.q.down.departure.topicOffset) rfl)
  have w104 := (shield e apart 104 ⟨104,by decide,by decide,by decide,rfl⟩ (by decide)).trans
    (tz.read 104 (word c.a.q.down.peerOffset) rfl)
  have inputs : PeerDown.Inputs (c.a.departure (c.frame+64)) (view p a).read64 := by
    refine ⟨⟨w64.trans peerEq.symm,?_,score,?_,?_,?_,header,prom,rows⟩,?_,retain,slot,len,list⟩
    · change (view p a).read64 (c.frame+64+8) = c.a.q.down.departure.now
      rw [BitVec.add_assoc]
      exact w72.trans timeEq.symm
    · change (view p a).read64 (c.frame+64+16) = word c.a.q.down.departure.rows.length
      rw [BitVec.add_assoc]
      exact w80
    · change (view p a).read64 (c.frame+64+24) = word c.a.q.down.departure.cellOffset
      rw [BitVec.add_assoc]
      exact w88
    · change (view p a).read64 (c.frame+64+32) = word c.a.q.down.departure.topicOffset
      rw [BitVec.add_assoc]
      exact w96
    · change (view p a).read64 (c.frame+64+40) = word c.a.q.down.peerOffset
      rw [BitVec.add_assoc]
      exact w104
  obtain ⟨b,rb,hb,pb⟩ := invokeDown e env ha site pa inputs
  obtain ⟨u,ru,hu,mu⟩ := afterDownYes e hb
  refine ⟨a,b,u,(rv.append rw).append (((((rd.append rf).append rg).append rj).append rz).append ra),rb,ru,hu,?_⟩
  rw [mu]
  exact pb

end Libp2p.ConnTeardown.RISCV64
