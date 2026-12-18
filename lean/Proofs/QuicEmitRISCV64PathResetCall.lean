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

theorem step_resetCall (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.resetCall,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l23 : Live c p s t 23 := f.live e pc
  let m23 := t
  have cond : c.q.wire ≠ 0 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path (by exact True.intro) agree
  have lhs23 : m23.regs.get? .x22 = some (c.q.wire) := by
    simp (disch := decide) only [m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have br23 := branch23 e l23 lhs23
  dsimp only at br23
  have test23 : ¬(c.q.wire = 0#64) := by simpa [bit,needsClose,QReset.status,QEvent.status] using cond
  erw [if_neg test23] at br23
  let m24 := proceed c.base 23 m23
  obtain ⟨h23,l24⟩ := l23.fall (j:=24) e rfl br23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have ptr24 : m24.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val24 : m24.regs.get? .x22 = some (c.q.wire) := by
    simp (disch := decide) only [m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  let m25 := storeAdvanced p c.base 24 m24 (c.frame+112) (c.q.wire)
  have ok24 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  obtain ⟨h24,l25⟩ := l24.store (j:=25) (word:=c.q.wire) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 22) (.Regidx 2) 112 rfl ok24 (alignWrite e ok24) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr24))
    (reg22 _ _ ((prepare_read (by decide)).trans val24)) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+112,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr24]; rfl
  have prior24 : Delta p c.rest t m24 := (Delta.refl p c.rest t).same rfl
  have delta24 : Delta p c.rest t m25 :=
    (Delta.set e prior24 ok24 (tailWord c 112 (by decide) (by decide)) (c.q.wire)).same rfl
  have ptr25 : m25.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ok25 : c.readable (c.state+1504) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(stateField c.q 1504 (by decide) (by decide)),rfl⟩))⟩
  have read25 : loadWord p m25 (c.state+1504) = word c.q.events := by
    rw [sameRead p (show m25.mem = m25.mem from rfl)]
    erw [sameRead p (show m25.mem = (storeWord p m24 (c.frame+112) (c.q.wire)).mem from rfl),stateOffset e _ _ (show c.localWord (c.frame+112) from ⟨112,by decide,by decide,rfl⟩)]
    rw [sameRead p (show m24.mem = t.mem from rfl)]
    exact md.offset
  let m26 := advanceRegister c.base 25 m25 .x10 (word c.q.events)
  obtain ⟨h25,l26⟩ := l25.load (j:=26) (ptr:=c.state) (a:=c.state+1504) (word:=word c.q.events) e
    (.Regidx 25) (.Regidx 10) 1504 .x10 id rfl ok25 (alignRead e ok25) rfl
    (reg25 _ _ ((prepare_read (by decide)).trans ptr25))
    read25 put10 rfl (by decide) rfl
  have r25 : Recorded c (event c.base 25 (some (c.state+1504,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x25).map (fun y => (y + (1504#64),8))) = _
    rw [ptr25]; rfl
  have lhs26 : m26.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m26,m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have rhs26 : m26.regs.get? .x10 = some ((word c.q.events)) := by
    simp (disch := decide) only [m26,m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex26 := Observed.RISCV64.execute_add (prepared c.base 26 m26) _ (.Regidx 10) (.Regidx 25) (.Regidx 10) _ _
    (reg25 _ _ ((prepare_read (by decide)).trans lhs26)) (reg10 _ _ ((prepare_read (by decide)).trans rhs26)) (put10 _ _)
  let m27 := advanceRegister c.base 26 m26 .x10 (c.state + (word c.q.events))
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x10 (c.state + (word c.q.events)) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have src27 : m27.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m27,m26,m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex27 := Observed.RISCV64.execute_addi (prepared c.base 27 m27) _ (.Regidx 2) (.Regidx 11) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src27)) (put11 _ _)
  let m28 := advanceRegister c.base 27 m27 .x11 (c.frame + 112#64)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x11 (c.frame + 112#64) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  let m29 := enterD28 c.base m28
  obtain ⟨h28,st⟩ := transferD28 e l28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.resetCall,g⟩) m29 :=
    r23 (r24 (r25 (r26 (r27 (r28 (.done _))))))
  have regs : registers c m29 (Edge.dst c.q ⟨.resetCall,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD28_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD28_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD28_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD28_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD28_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD28_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.resetCall,g⟩ (Job.reset (reset c.q g))) m29 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD28 c.base m28).regs.get? .x1 = some (c.base+116)
      rw [enterD28,read_put_other _ _ _ _ (by decide),read_put,linkD28]
    · change m29.regs.get? .x2 = some c.frame
      simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD28_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
    · change m29.regs.get? .x10 = some (c.state+word c.q.events)
      simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD28_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
    · change m29.regs.get? .x11 = some (c.frame+112)
      simp (disch := decide) only [m29,m28,m27,m26,m25,m24,m23,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD28_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
    · intro a ha
      cases ha
  have readBack112 : loadWord p m29 (c.frame+112) = c.q.wire := by
    rw [sameRead p (show m29.mem = (storeWord p m24 (c.frame+112) (c.q.wire)).mem from rfl),latest e _ ok24]
  have pack : packed (c.instanceAt ⟨.resetCall,g⟩ (Job.reset (reset c.q g))) (loadWord p m29) (second (c.instanceAt ⟨.resetCall,g⟩ (Job.reset (reset c.q g)))) := by
    simpa [packed,Call.instanceAt,context,second,Call.buffers,BitVec.add_assoc,reset,opening,closing,take,writing] using (show loadWord p m29 (c.frame+112) = c.q.wire from readBack112)
  have frameOut : Frame c p s m29 := f.more e st (delta24.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.resetCall,g⟩) m29 := by
    rw [modelCall c p s rs _ (Job.reset (reset c.q g)) ok rfl]
    exact Delta.same (P:=c.scratch) (agree.localStore (localWord e 112 (by decide) (by decide)) (c.q.wire)) rfl
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.reset (reset c.q g))) rfl frameOut regs args pack same
  exact ⟨u,⟨m29,seg,call⟩,next⟩

end Libp2p.QuicEmit.RISCV64
