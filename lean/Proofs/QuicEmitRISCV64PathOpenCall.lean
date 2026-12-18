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

theorem step_openCall (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.openCall,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l32 : Live c p s t 32 := f.live e pc
  let m32 := t
  have cond : bit g.flags 2 := ok
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path (by exact True.intro) agree
  have src32 : m32.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex32 := ShellSize.RISCV64.execute_andi (prepared c.base 32 m32) _ (.Regidx 21) (.Regidx 5) 2 _
    (reg21 _ _ ((prepare_read (by decide)).trans src32)) (put5 _ _)
  let m33 := advanceRegister c.base 32 m32 .x5 (g.flags &&& 2#64)
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x5 (g.flags &&& 2#64) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have lhs33 : m33.regs.get? .x5 = some ((g.flags &&& 2#64)) := by
    simp (disch := decide) only [m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have br33 := branch33 e l33 lhs33
  dsimp only at br33
  have test33 : ¬((g.flags &&& 2#64) = 0#64) := by simpa [bit,needsClose,QReset.status,QEvent.status] using cond
  erw [if_neg test33] at br33
  let m34 := proceed c.base 33 m33
  obtain ⟨h33,l34⟩ := l33.fall (j:=34) e rfl br33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have ex34 := Observed.RISCV64.execute_addi (prepared c.base 34 m34) _ (.Regidx 0) (.Regidx 10) 3 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 34 m34) = .ok 0#64 _ from rfl) (put10 _ _)
  let m35 := advanceRegister c.base 34 m34 .x10 (3#64)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x10 (3#64) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have ex35 := Observed.RISCV64.execute_addi (prepared c.base 35 m35) _ (.Regidx 0) (.Regidx 11) 32 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 35 m35) = .ok 0#64 _ from rfl) (put11 _ _)
  let m36 := advanceRegister c.base 35 m35 .x11 (32#64)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x11 (32#64) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have ptr36 : m36.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val36 : m36.regs.get? .x10 = some (3) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  let m37 := storeAdvanced p c.base 36 m36 (c.frame+112) (3)
  have ok36 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  obtain ⟨h36,l37⟩ := l36.store (j:=37) (word:=3) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 10) (.Regidx 2) 112 rfl ok36 (alignWrite e ok36) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr36))
    (reg10 _ _ ((prepare_read (by decide)).trans val36)) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+112,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr36]; rfl
  have prior36 : Delta p c.rest t m36 := (Delta.refl p c.rest t).same rfl
  have delta36 : Delta p c.rest t m37 :=
    (Delta.set e prior36 ok36 (tailWord c 112 (by decide) (by decide)) (3)).same rfl
  have ptr37 : m37.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val37 : m37.regs.get? .x11 = some (32) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  let m38 := storeAdvanced p c.base 37 m37 (c.frame+120) (32)
  have ok37 : c.writable (c.frame+120) := .inl ⟨120,by decide,by decide,rfl⟩
  obtain ⟨h37,l38⟩ := l37.store (j:=38) (word:=32) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 11) (.Regidx 2) 120 rfl ok37 (alignWrite e ok37) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr37))
    (reg11 _ _ ((prepare_read (by decide)).trans val37)) rfl
  have r37 : Recorded c (event c.base 37 (some (c.frame+120,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr37]; rfl
  have prior37 : Delta p c.rest t m37 := delta36.same rfl
  have delta37 : Delta p c.rest t m38 :=
    (Delta.set e prior37 ok37 (tailWord c 120 (by decide) (by decide)) (32)).same rfl
  have ptr38 : m38.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ok38 : c.readable (c.state+1504) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(stateField c.q 1504 (by decide) (by decide)),rfl⟩))⟩
  have read38 : loadWord p m38 (c.state+1504) = word c.q.events := by
    rw [sameRead p (show m38.mem = m38.mem from rfl)]
    erw [sameRead p (show m38.mem = (storeWord p m37 (c.frame+120) (32)).mem from rfl),stateOffset e _ _ (show c.localWord (c.frame+120) from ⟨120,by decide,by decide,rfl⟩)]
    erw [sameRead p (show m37.mem = (storeWord p m36 (c.frame+112) (3)).mem from rfl),stateOffset e _ _ (show c.localWord (c.frame+112) from ⟨112,by decide,by decide,rfl⟩)]
    rw [sameRead p (show m36.mem = t.mem from rfl)]
    exact md.offset
  let m39 := advanceRegister c.base 38 m38 .x10 (word c.q.events)
  obtain ⟨h38,l39⟩ := l38.load (j:=39) (ptr:=c.state) (a:=c.state+1504) (word:=word c.q.events) e
    (.Regidx 25) (.Regidx 10) 1504 .x10 id rfl ok38 (alignRead e ok38) rfl
    (reg25 _ _ ((prepare_read (by decide)).trans ptr38))
    read38 put10 rfl (by decide) rfl
  have r38 : Recorded c (event c.base 38 (some (c.state+1504,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x25).map (fun y => (y + (1504#64),8))) = _
    rw [ptr38]; rfl
  have lhs39 : m39.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have rhs39 : m39.regs.get? .x10 = some ((word c.q.events)) := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex39 := Observed.RISCV64.execute_add (prepared c.base 39 m39) _ (.Regidx 10) (.Regidx 25) (.Regidx 10) _ _
    (reg25 _ _ ((prepare_read (by decide)).trans lhs39)) (reg10 _ _ ((prepare_read (by decide)).trans rhs39)) (put10 _ _)
  let m40 := advanceRegister c.base 39 m39 .x10 (c.state + (word c.q.events))
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x10 (c.state + (word c.q.events)) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have src40 : m40.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex40 := Observed.RISCV64.execute_addi (prepared c.base 40 m40) _ (.Regidx 2) (.Regidx 11) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src40)) (put11 _ _)
  let m41 := advanceRegister c.base 40 m40 .x11 (c.frame + 112#64)
  obtain ⟨h40,l41⟩ := l40.writeReg (j:=41) e .x11 (c.frame + 112#64) rfl (by decide) rfl ex40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  have src41 : m41.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have ex41 := Observed.RISCV64.execute_addi (prepared c.base 41 m41) _ (.Regidx 2) (.Regidx 12) 128 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src41)) (put12 _ _)
  let m42 := advanceRegister c.base 41 m41 .x12 (c.frame + 128#64)
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x12 (c.frame + 128#64) rfl (by decide) rfl ex41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  let m43 := enterD42 c.base m42
  obtain ⟨h42,st⟩ := transferD42 e l42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.openCall,g⟩) m43 :=
    r32 (r33 (r34 (r35 (r36 (r37 (r38 (r39 (r40 (r41 (r42 (.done _)))))))))))
  have regs : registers c m43 (Edge.dst c.q ⟨.openCall,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD42_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD42_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD42_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD42_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD42_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD42_other,sp,k9,k18,k20,k21,k22,k25,Edge.dst,opened,bump,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.openCall,g⟩ (Job.reserve (opening g))) m43 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD42 c.base m42).regs.get? .x1 = some (c.base+172)
      rw [enterD42,read_put_other _ _ _ _ (by decide),read_put,linkD42]
    · change m43.regs.get? .x2 = some c.frame
      simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD42_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
    · change m43.regs.get? .x10 = some (c.state+word c.q.events)
      simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD42_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
    · change m43.regs.get? .x11 = some (c.frame+112)
      simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD42_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
    · intro a ha
      have hdest : some (c.frame+128) = some a := by simpa [third,Invocation.third,Call.instanceAt,context,Call.buffers,BitVec.add_assoc,Addresses.body,Addresses.events,writing,QEvent.Reservation.offset,Cursor.pos,QRoom.headerBytes] using ha
      cases Option.some.inj hdest
      simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD42_other,sp,k9,k18,k20,k21,k22,k25] <;> rfl
  have readBack112 : loadWord p m43 (c.frame+112) = 3 := by
    erw [sameRead p (show m43.mem = (storeWord p m37 (c.frame+120) (32)).mem from rfl),stackAfter e _ _ ok37 112 120 (by decide) (by decide) rfl]
    rw [sameRead p (show m37.mem = (storeWord p m36 (c.frame+112) (3)).mem from rfl)]
    exact latest e m36 ok36 (3)
  have readBack120 : loadWord p m43 (c.frame+120) = 32 := by
    rw [sameRead p (show m43.mem = (storeWord p m37 (c.frame+120) (32)).mem from rfl)]
    exact latest e m37 ok37 (32)
  have pack : packed (c.instanceAt ⟨.openCall,g⟩ (Job.reserve (opening g))) (loadWord p m43) (second (c.instanceAt ⟨.openCall,g⟩ (Job.reserve (opening g)))) := by
    simpa [packed,Call.instanceAt,context,second,Call.buffers,BitVec.add_assoc,reset,opening,closing,take,writing] using (show loadWord p m43 (c.frame+112) = 3 ∧ loadWord p m43 (c.frame+120) = 32 from ⟨readBack112,readBack120⟩)
  have frameOut : Frame c p s m43 := f.more e st (delta37.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.openCall,g⟩) m43 := by
    rw [modelCall c p s rs _ (Job.reserve (opening g)) ok rfl]
    exact Delta.same (P:=c.scratch) ((agree.localStore (localWord e 112 (by decide) (by decide)) (3)).localStore (localWord e 120 (by decide) (by decide)) (32)) rfl
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.reserve (opening g))) rfl frameOut regs args pack same
  exact ⟨u,⟨m43,seg,call⟩,next⟩

end Libp2p.QuicEmit.RISCV64
