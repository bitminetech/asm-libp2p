import Proofs.OnDisconnectARM64Probe

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {r : Round} {before : States c.a}

theorem dispatch (e : Boundary c s) (env : CloseEnvironment c s before r)
    (h : At c s t (c.base+136)) (keep : Saved c t.mem)
    (prev : before (project c.a t.mem))
    (arg : t.readReg64 .x4 = word (ConnClose.offset r.request)) :
    ∃ b tr u, Segment c.base t (closeArgsEvents c ++ closeCallEvents c) b ∧
      CloseRun c r b tr u ∧ At c s u (c.base+160) ∧ Saved c u.mem ∧
      closeState c r.request before (project c.a u.mem) ∧
      u.mem.read64 (c.frame+80) = t.mem.read64 (c.frame+80) := by
  obtain ⟨a,ra,ha,ma,a0,a1,a2,a3⟩ := closeArgs e h arg
  obtain ⟨b,rb,hb,site,intact,beyond⟩ := toClose e ha a0 a1 a2 a3
  have ka : Saved c a.mem := by rw [ma]; exact Saved.put e keep 48 (by decide) _
  have kb := ka.keep (shield e beyond)
  have pa : before (project c.a a.mem) := by
    rw [ma]
    exact carry prev (placeData e _ (⟨48,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+48)) _)
  have slot : b.mem.read64 (c.frame+48) = word (ConnClose.offset r.request) := by
    refine (shield e beyond 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    rw [ma]
    exact savedHere _ _ _
  obtain ⟨tr,u,run,hu,safe,post⟩ := invokeClose e env hb site (carry pa intact) kb.reason slot
  refine ⟨b,tr,u,ra.append rb,run,hu,kb.keep safe,post,?_⟩
  refine (safe 80 ⟨80,by decide,by decide,by decide,rfl⟩ (by decide)).trans ((shield e beyond 80 ⟨80,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_)
  rw [ma]
  exact savedWord e _ (c.frame+48) (c.frame+80) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨80,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])

theorem iterate (e : Boundary c s) {last : Bool} (pick : Pick c.a.q r last)
    (env : Ready c s before r) (h : At c s t (c.base+104)) (keep : Saved c t.mem)
    (prev : before (project c.a t.mem)) :
    ∃ x u, Iteration c r last t x u ∧
      (if last then At c s u (c.base+172) else At c s u (c.base+104)) ∧ Saved c u.mem ∧
      closeState c r.request before (project c.a u.mem) := by
  obtain ⟨a,b,ra,rb,hb,kb,pb,out⟩ := probe e env.1 h keep prev
  obtain ⟨d,rd,hd,md,arg,test⟩ := chooseSlot e pick hb kb out
  obtain ⟨f,tr,g,rf,rg,hg,kg,pg,slot⟩ := dispatch e env.2 hd (by rw [md]; exact kb)
    (by rw [md]; exact pb) arg
  have check : g.mem.read64 (c.frame+80) = word (other c.a.q r) := by rw [slot,md,out]
  obtain ⟨v,rv,hv,mv,v4⟩ := readAgain e hg check
  have select : Segment c.base b (selectEvents c last) f := by
    simpa only [choiceEvents,selectEvents,List.append_assoc] using rd.append rf
  cases last with
  | true =>
    obtain ⟨u,ru,hu,mu⟩ := repeatCloseNo e hv v4 (test.mpr rfl)
    refine ⟨(a,tr),u,⟨b,f,g,ra,rb,select,rg,rv.append ru⟩,hu,?_,?_⟩
    · rw [mu,mv]; exact kg
    · rw [mu,mv]; exact pg
  | false =>
    obtain ⟨u,ru,hu,mu⟩ := repeatCloseYes e hv v4 (fun eq => Bool.false_ne_true (test.mp eq))
    refine ⟨(a,tr),u,⟨b,f,g,ra,rb,select,rg,rv.append ru⟩,hu,?_,?_⟩
    · rw [mu,mv]; exact kg
    · rw [mu,mv]; exact pg


end Libp2p.OnDisconnect.ARM64
