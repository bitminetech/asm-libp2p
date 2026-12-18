import Proofs.GSRpcRISCV64Shifts
import Proofs.QuicEmitRISCV64Words
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement

open SeenFind (AtByte)
variable {m n : Machine} {rs : List Record} {z : Spot}

private theorem removeState (a b : Word) : a + b - a = b := by bv_omega

theorem step_closeCall (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.closeCall,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l130 : Live c p s t 130 := f.live e pc
  let m130 := t
  have cond : needsClose g := ok
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path (by exact True.intro) agree
  have src130 : m130.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex130 := ShellSize.RISCV64.execute_andi (prepared c.base 130 m130) _ (.Regidx 21) (.Regidx 5) 8 _
    (reg21 _ _ ((prepare_read (by decide)).trans src130)) (put5 _ _)
  let m131 := advanceRegister c.base 130 m130 .x5 (g.flags &&& 8#64)
  obtain ⟨h130,l131⟩ := l130.writeReg (j:=131) e .x5 (g.flags &&& 8#64) rfl (by decide) rfl ex130
  have r130 : Recorded c (event c.base 130) m130 m131 := h130.recorded rfl
  have lhs131 : m131.regs.get? .x5 = some ((g.flags &&& 8#64)) := by
    simp (disch := decide) only [m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have br131 := branch131 e l131 lhs131
  dsimp only at br131
  have test131 : ¬((g.flags &&& 8#64) = 0#64) := by simpa [bit] using cond.1
  erw [if_neg test131] at br131
  let m132 := proceed c.base 131 m131
  obtain ⟨h131,l132⟩ := l131.fall (j:=132) e rfl br131
  have r131 : Recorded c (event c.base 131) m131 m132 := h131.recorded rfl
  have src132 : m132.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex132 := ShellSize.RISCV64.execute_andi (prepared c.base 132 m132) _ (.Regidx 21) (.Regidx 5) 16 _
    (reg21 _ _ ((prepare_read (by decide)).trans src132)) (put5 _ _)
  let m133 := advanceRegister c.base 132 m132 .x5 (g.flags &&& 16#64)
  obtain ⟨h132,l133⟩ := l132.writeReg (j:=133) e .x5 (g.flags &&& 16#64) rfl (by decide) rfl ex132
  have r132 : Recorded c (event c.base 132) m132 m133 := h132.recorded rfl
  have lhs133 : m133.regs.get? .x5 = some ((g.flags &&& 16#64)) := by
    simp (disch := decide) only [m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have br133 := branch133 e l133 lhs133
  dsimp only at br133
  have test133 : ¬((g.flags &&& 16#64) ≠ 0#64) := by simpa [bit] using cond.2
  erw [if_neg test133] at br133
  let m134 := proceed c.base 133 m133
  obtain ⟨h133,l134⟩ := l133.fall (j:=134) e rfl br133
  have r133 : Recorded c (event c.base 133) m133 m134 := h133.recorded rfl
  have ex134 := Observed.RISCV64.execute_addi (prepared c.base 134 m134) _ (.Regidx 0) (.Regidx 10) 5 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 134 m134) = .ok 0#64 _ from rfl) (put10 _ _)
  let m135 := advanceRegister c.base 134 m134 .x10 (5#64)
  obtain ⟨h134,l135⟩ := l134.writeReg (j:=135) e .x10 (5#64) rfl (by decide) rfl ex134
  have r134 : Recorded c (event c.base 134) m134 m135 := h134.recorded rfl
  have ex135 := Observed.RISCV64.execute_addi (prepared c.base 135 m135) _ (.Regidx 0) (.Regidx 11) 24 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 135 m135) = .ok 0#64 _ from rfl) (put11 _ _)
  let m136 := advanceRegister c.base 135 m135 .x11 (24#64)
  obtain ⟨h135,l136⟩ := l135.writeReg (j:=136) e .x11 (24#64) rfl (by decide) rfl ex135
  have r135 : Recorded c (event c.base 135) m135 m136 := h135.recorded rfl
  have ptr136 : m136.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val136 : m136.regs.get? .x10 = some (5) := by
    simp (disch := decide) only [m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  let m137 := storeAdvanced p c.base 136 m136 (c.frame+112) (5)
  have ok136 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  obtain ⟨h136,l137⟩ := l136.store (j:=137) (word:=5) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 10) (.Regidx 2) 112 rfl ok136 (alignWrite e ok136) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr136))
    (reg10 _ _ ((prepare_read (by decide)).trans val136)) rfl
  have r136 : Recorded c (event c.base 136 (some (c.frame+112,8))) m136 m137 := by
    apply h136.recorded
    change event c.base 136 ((m136.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr136]; rfl
  have prior136 : Delta p c.rest t m136 := (Delta.refl p c.rest t).same rfl
  have delta136 : Delta p c.rest t m137 :=
    (Delta.set e prior136 ok136 (tailWord c 112 (by decide) (by decide)) (5)).same rfl
  have ptr137 : m137.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val137 : m137.regs.get? .x11 = some (24) := by
    simp (disch := decide) only [m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  let m138 := storeAdvanced p c.base 137 m137 (c.frame+120) (24)
  have ok137 : c.writable (c.frame+120) := .inl ⟨120,by decide,by decide,rfl⟩
  obtain ⟨h137,l138⟩ := l137.store (j:=138) (word:=24) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 11) (.Regidx 2) 120 rfl ok137 (alignWrite e ok137) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr137))
    (reg11 _ _ ((prepare_read (by decide)).trans val137)) rfl
  have r137 : Recorded c (event c.base 137 (some (c.frame+120,8))) m137 m138 := by
    apply h137.recorded
    change event c.base 137 ((m137.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr137]; rfl
  have prior137 : Delta p c.rest t m137 := delta136.same rfl
  have delta137 : Delta p c.rest t m138 :=
    (Delta.set e prior137 ok137 (tailWord c 120 (by decide) (by decide)) (24)).same rfl
  have ptr138 : m138.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ok138 : c.readable (c.state+1504) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(stateField c.q 1504 (by decide) (by decide)),rfl⟩))⟩
  have read138 : loadWord p m138 (c.state+1504) = word c.q.events := by
    rw [sameRead p (show m138.mem = m138.mem from rfl)]
    erw [sameRead p (show m138.mem = (storeWord p m137 (c.frame+120) (24)).mem from rfl),stateOffset e _ _ (show c.localWord (c.frame+120) from ⟨120,by decide,by decide,rfl⟩)]
    erw [sameRead p (show m137.mem = (storeWord p m136 (c.frame+112) (5)).mem from rfl),stateOffset e _ _ (show c.localWord (c.frame+112) from ⟨112,by decide,by decide,rfl⟩)]
    rw [sameRead p (show m136.mem = t.mem from rfl)]
    exact md.offset
  let m139 := advanceRegister c.base 138 m138 .x10 (word c.q.events)
  obtain ⟨h138,l139⟩ := l138.load (j:=139) (ptr:=c.state) (a:=c.state+1504) (word:=word c.q.events) e
    (.Regidx 25) (.Regidx 10) 1504 .x10 id rfl ok138 (alignRead e ok138) rfl
    (reg25 _ _ ((prepare_read (by decide)).trans ptr138))
    read138 put10 rfl (by decide) rfl
  have r138 : Recorded c (event c.base 138 (some (c.state+1504,8))) m138 m139 := by
    apply h138.recorded
    change event c.base 138 ((m138.regs.get? .x25).map (fun y => (y + (1504#64),8))) = _
    rw [ptr138]; rfl
  have lhs139 : m139.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have rhs139 : m139.regs.get? .x10 = some ((word c.q.events)) := by
    simp (disch := decide) only [m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex139 := Observed.RISCV64.execute_add (prepared c.base 139 m139) _ (.Regidx 10) (.Regidx 25) (.Regidx 10) _ _
    (reg25 _ _ ((prepare_read (by decide)).trans lhs139)) (reg10 _ _ ((prepare_read (by decide)).trans rhs139)) (put10 _ _)
  let m140 := advanceRegister c.base 139 m139 .x10 (c.state + (word c.q.events))
  obtain ⟨h139,l140⟩ := l139.writeReg (j:=140) e .x10 (c.state + (word c.q.events)) rfl (by decide) rfl ex139
  have r139 : Recorded c (event c.base 139) m139 m140 := h139.recorded rfl
  have src140 : m140.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex140 := Observed.RISCV64.execute_addi (prepared c.base 140 m140) _ (.Regidx 2) (.Regidx 11) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src140)) (put11 _ _)
  let m141 := advanceRegister c.base 140 m140 .x11 (c.frame + 112#64)
  obtain ⟨h140,l141⟩ := l140.writeReg (j:=141) e .x11 (c.frame + 112#64) rfl (by decide) rfl ex140
  have r140 : Recorded c (event c.base 140) m140 m141 := h140.recorded rfl
  have src141 : m141.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex141 := Observed.RISCV64.execute_addi (prepared c.base 141 m141) _ (.Regidx 2) (.Regidx 12) 128 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src141)) (put12 _ _)
  let m142 := advanceRegister c.base 141 m141 .x12 (c.frame + 128#64)
  obtain ⟨h141,l142⟩ := l141.writeReg (j:=142) e .x12 (c.frame + 128#64) rfl (by decide) rfl ex141
  have r141 : Recorded c (event c.base 141) m141 m142 := h141.recorded rfl
  let m143 := enterD142 c.base m142
  obtain ⟨h142,st⟩ := transferD142 e l142
  have r142 : Recorded c (event c.base 142) m142 m143 := h142.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.closeCall,g⟩) m143 :=
    r130 (r131 (r132 (r133 (r134 (r135 (r136 (r137 (r138 (r139 (r140 (r141 (r142 (.done _)))))))))))))
  have regs : registers c m143 (Edge.dst c.q ⟨.closeCall,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD142_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD142_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD142_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD142_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD142_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD142_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.closeCall,g⟩ (Job.reserve (closing g))) m143 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD142 c.base m142).regs.get? .x1 = some (c.base+572)
      rw [enterD142,read_put_other _ _ _ _ (by decide),read_put,linkD142]
    · change m143.regs.get? .x2 = some c.frame
      simp (disch := decide) only [m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD142_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
    · change m143.regs.get? .x10 = some (c.state+word c.q.events)
      simp (disch := decide) only [m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD142_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
    · change m143.regs.get? .x11 = some (c.frame+112)
      simp (disch := decide) only [m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD142_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
    · intro a ha
      have hdest : some (c.frame+128) = some a := by simpa [third,Invocation.third,Call.instanceAt,context,Call.buffers,BitVec.add_assoc,Addresses.body,Addresses.events,writing,QEvent.Reservation.offset,Cursor.pos,QRoom.headerBytes] using ha
      cases Option.some.inj hdest
      simp (disch := decide) only [m143,m142,m141,m140,m139,m138,m137,m136,m135,m134,m133,m132,m131,m130,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD142_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have readBack112 : loadWord p m143 (c.frame+112) = 5 := by
    erw [sameRead p (show m143.mem = (storeWord p m137 (c.frame+120) (24)).mem from rfl),stackAfter e _ _ ok137 112 120 (by decide) (by decide) rfl]
    rw [sameRead p (show m137.mem = (storeWord p m136 (c.frame+112) (5)).mem from rfl)]
    exact latest e m136 ok136 (5)
  have readBack120 : loadWord p m143 (c.frame+120) = 24 := by
    rw [sameRead p (show m143.mem = (storeWord p m137 (c.frame+120) (24)).mem from rfl)]
    exact latest e m137 ok137 (24)
  have pack : packed (c.instanceAt ⟨.closeCall,g⟩ (Job.reserve (closing g))) (loadWord p m143) (second (c.instanceAt ⟨.closeCall,g⟩ (Job.reserve (closing g)))) := by
    simpa [packed,Call.instanceAt,context,second,Call.buffers,BitVec.add_assoc,reset,opening,closing,take,writing] using (show loadWord p m143 (c.frame+112) = 5 ∧ loadWord p m143 (c.frame+120) = 24 from ⟨readBack112,readBack120⟩)
  have frameOut : Frame c p s m143 := f.more e st (delta137.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.closeCall,g⟩) m143 := by
    rw [modelCall c p s rs _ (Job.reserve (closing g)) ok rfl]
    exact Delta.same (P:=c.scratch) ((agree.localStore (localWord e 112 (by decide) (by decide)) (5)).localStore (localWord e 120 (by decide) (by decide)) (24)) rfl
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.reserve (closing g))) rfl frameOut regs args pack same
  exact ⟨u,⟨m143,seg,call⟩,next⟩

end Libp2p.QuicEmit.RISCV64
