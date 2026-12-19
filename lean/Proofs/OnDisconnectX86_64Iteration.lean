import Proofs.OnDisconnectX86_64Probe

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {r : Round} {before : States c.a}

theorem dispatch (e : Boundary rights c s) (env : CloseEnvironment rights c s before r)
    (h : At c s t (c.base+156)) (keep : Saved c (view t.mem))
    (prev : before (project c.a (view t.mem)))
    (arg : t.regs.r8 = word (ConnClose.offset r.request)) :
    ∃ b tr u, Segment rights c.base t (closeArgsEvents c ++ closeCallEvents c) b ∧
      CloseRun rights c r b tr u ∧ At c s u (c.base+186) ∧ Saved c (view u.mem) ∧
      closeState c r.request before (project c.a (view u.mem)) ∧
      (view u.mem).read64 (c.frame+80) = (view t.mem).read64 (c.frame+80) := by
  obtain ⟨a,ra,ha,ma,a0,a1,a2,a3⟩ := closeArgs e h arg
  obtain ⟨b,rb,hb,site,intact,beyond⟩ := toClose e ha a0 a1 a2 a3
  have ka : Saved c (view a.mem) := by rw [ma]; exact Saved.put e keep 48 (by decide) _
  have kb := ka.keep (shield e beyond)
  have pa : before (project c.a (view a.mem)) := by
    rw [ma]
    exact carry prev (placeData e _ (⟨48,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+48)) _)
  have slot : (view b.mem).read64 (c.frame+48) = word (ConnClose.offset r.request) := by
    refine (shield e beyond 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    rw [ma]
    exact savedHere _ _ _
  obtain ⟨tr,u,run,hu,safe,post⟩ := invokeClose e env hb site (carry pa intact) kb.reason slot
  refine ⟨b,tr,u,ra.append rb,run,hu,kb.keep safe,post,?_⟩
  refine (safe 80 ⟨80,by decide,by decide,by decide,rfl⟩ (by decide)).trans ((shield e beyond 80 ⟨80,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_)
  rw [ma]
  exact savedWord e _ (c.frame+48) (c.frame+80) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨80,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])

theorem iterate (e : Boundary rights c s) {last : Bool} (pick : Pick c.a.q r last)
    (env : Ready rights c s before r) (h : At c s t (c.base+120)) (keep : Saved c (view t.mem))
    (prev : before (project c.a (view t.mem))) :
    ∃ x u, Iteration rights c r last t x u ∧
      (if last then At c s u (c.base+197) else At c s u (c.base+120)) ∧ Saved c (view u.mem) ∧
      closeState c r.request before (project c.a (view u.mem)) := by
  obtain ⟨a,b,ra,rb,hb,kb,pb,out⟩ := probe e env.1 h keep prev
  obtain ⟨d,rd,hd,md,arg,test⟩ := chooseSlot e pick hb kb out
  obtain ⟨f,tr,g,rf,rg,hg,kg,pg,slot⟩ := dispatch e env.2 hd (by rw [md]; exact kb)
    (by rw [md]; exact pb) arg
  have check : (view g.mem).read64 (c.frame+80) = word (other c.a.q r) := by rw [slot,md,out]
  obtain ⟨v,rv,hv,mv,v4⟩ := readAgain e hg check
  have select : Segment rights c.base b (selectEvents c last) f := by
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


end Libp2p.OnDisconnect.X86_64
