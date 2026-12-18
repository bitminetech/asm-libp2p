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

theorem step_closeDone (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.closeDone,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l143 : Live c p s t 143 := f.live e pc
  let m143 := t
  have cond : (closing g).enough := ok
  have reply : t.regs.get? .x10 = some (QEvent.status (closing g)) ∧ ((closing g).enough → loadWord p t (c.frame+128) = word (closing g).offset) := ans
  obtain ⟨status,receipt⟩ := reply
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path (by exact True.intro) agree
  have space : 24 ≤ g.room.toNat := reserveSize valid (r:=(closing g)) rfl cond
  have nonzero := notNull e valid (by omega)
  have lhs143 : m143.regs.get? .x10 = some ((QEvent.status (closing g))) := by
    simp (disch := decide) only [m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have br143 := branch143 e l143 lhs143
  dsimp only at br143
  have test143 : ¬((QEvent.status (closing g)) ≠ 0#64) := by simp [QReset.status,QEvent.status,cond]
  erw [if_neg test143] at br143
  let m144 := proceed c.base 143 m143
  obtain ⟨h143,l144⟩ := l143.fall (j:=144) e rfl br143
  have r143 : Recorded c (event c.base 143) m143 m144 := h143.recorded rfl
  have ptr144 : m144.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ok144 : c.readable (c.state+1504) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(stateField c.q 1504 (by decide) (by decide)),rfl⟩))⟩
  have read144 : loadWord p m144 (c.state+1504) = word c.q.events := by
    rw [sameRead p (show m144.mem = t.mem from rfl)]
    exact md.offset
  let m145 := advanceRegister c.base 144 m144 .x10 (word c.q.events)
  obtain ⟨h144,l145⟩ := l144.load (j:=145) (ptr:=c.state) (a:=c.state+1504) (word:=word c.q.events) e
    (.Regidx 25) (.Regidx 10) 1504 .x10 id rfl ok144 (alignRead e ok144) rfl
    (reg25 _ _ ((prepare_read (by decide)).trans ptr144))
    read144 put10 rfl (by decide) rfl
  have r144 : Recorded c (event c.base 144 (some (c.state+1504,8))) m144 m145 := by
    apply h144.recorded
    change event c.base 144 ((m144.regs.get? .x25).map (fun y => (y + (1504#64),8))) = _
    rw [ptr144]; rfl
  have lhs145 : m145.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have rhs145 : m145.regs.get? .x10 = some ((word c.q.events)) := by
    simp (disch := decide) only [m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ex145 := Observed.RISCV64.execute_add (prepared c.base 145 m145) _ (.Regidx 10) (.Regidx 25) (.Regidx 10) _ _
    (reg25 _ _ ((prepare_read (by decide)).trans lhs145)) (reg10 _ _ ((prepare_read (by decide)).trans rhs145)) (put10 _ _)
  let m146 := advanceRegister c.base 145 m145 .x10 (c.state + (word c.q.events))
  obtain ⟨h145,l146⟩ := l145.writeReg (j:=146) e .x10 (c.state + (word c.q.events)) rfl (by decide) rfl ex145
  have r145 : Recorded c (event c.base 145) m145 m146 := h145.recorded rfl
  have ptr146 : m146.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ok146 : c.readable (c.frame+128) 8 := ⟨rfl,.inl (.inl ⟨128,by decide,by decide,rfl⟩)⟩
  have read146 : loadWord p m146 (c.frame+128) = word g.pos := by
    rw [sameRead p (show m146.mem = t.mem from rfl)]
    exact receipt cond
  let m147 := advanceRegister c.base 146 m146 .x5 (word g.pos)
  obtain ⟨h146,l147⟩ := l146.load (j:=147) (ptr:=c.frame) (a:=c.frame+128) (word:=word g.pos) e
    (.Regidx 2) (.Regidx 5) 128 .x5 id rfl ok146 (alignRead e ok146) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr146))
    read146 put5 rfl (by decide) rfl
  have r146 : Recorded c (event c.base 146 (some (c.frame+128,8))) m146 m147 := by
    apply h146.recorded
    change event c.base 146 ((m146.regs.get? .x2).map (fun y => (y + (128#64),8))) = _
    rw [ptr146]; rfl
  have lhs147 : m147.regs.get? .x10 = some ((c.state + (word c.q.events))) := by
    simp (disch := decide) only [m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have rhs147 : m147.regs.get? .x5 = some ((word g.pos)) := by
    simp (disch := decide) only [m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ex147 := Observed.RISCV64.execute_add (prepared c.base 147 m147) _ (.Regidx 5) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs147)) (reg5 _ _ ((prepare_read (by decide)).trans rhs147)) (put10 _ _)
  let m148 := advanceRegister c.base 147 m147 .x10 ((c.state + (word c.q.events)) + (word g.pos))
  obtain ⟨h147,l148⟩ := l147.writeReg (j:=148) e .x10 ((c.state + (word c.q.events)) + (word g.pos)) rfl (by decide) rfl ex147
  have r147 : Recorded c (event c.base 147) m147 m148 := h147.recorded rfl
  let m150 := redirect c.base 148 150 m148
  obtain ⟨h148,l150⟩ := jump148 e l148
  have r148 : Recorded c (event c.base 148) m148 m150 := h148.recorded rfl
  have lhs150 : m150.regs.get? .x10 = some (((c.state + (word c.q.events)) + (word g.pos))) := by
    simp (disch := decide) only [m150,m148,m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have br150 := branch150 e l150 lhs150
  dsimp only at br150
  have test150 : ¬(((c.state + (word c.q.events)) + (word g.pos)) = 0#64) := by simpa [Addresses.pos,Addresses.events,Call.buffers,BitVec.add_assoc,QEvent.Reservation.offset,Cursor.pos,opening,writing,closing,QRoom.headerBytes] using nonzero
  erw [if_neg test150] at br150
  let m151 := proceed c.base 150 m150
  obtain ⟨h150,l151⟩ := l150.fall (j:=151) e rfl br150
  have r150 : Recorded c (event c.base 150) m150 m151 := h150.recorded rfl
  have ptr151 : m151.regs.get? .x10 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m151,m150,m148,m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val151 : m151.regs.get? .x22 = some (c.q.wire) := by
    simp (disch := decide) only [m151,m150,m148,m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  let m152 := storeAdvanced p c.base 151 m151 ((c.buffers.pos c.q g)+16) (c.q.wire)
  have ok151 : c.writable ((c.buffers.pos c.q g)+16) := .inr (.inr ⟨_,(recordField valid 16 (by decide) (by omega)),by simp [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h151,l152⟩ := l151.store (j:=152) (word:=c.q.wire) (ptr:=(c.buffers.pos c.q g)) (a:=(c.buffers.pos c.q g)+16) e
    (.Regidx 22) (.Regidx 10) 16 rfl ok151 (alignWrite e ok151) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr151))
    (reg22 _ _ ((prepare_read (by decide)).trans val151)) rfl
  have r151 : Recorded c (event c.base 151 (some ((c.buffers.pos c.q g)+16,8))) m151 m152 := by
    apply h151.recorded
    change event c.base 151 ((m151.regs.get? .x10).map (fun y => (y + (16#64),8))) = _
    rw [ptr151]; rfl
  have prior151 : Delta p c.rest t m151 := (Delta.refl p c.rest t).same rfl
  have delta151 : Delta p c.rest t m152 :=
    (Delta.set e prior151 ok151 (by intro a ha; apply Or.inr; apply Or.inl; apply statePart e (recordField valid 16 (by decide) (by omega)); simpa [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using ha) (c.q.wire)).same rfl
  have src152 : m152.regs.get? .x21 = some (g.flags) := by
    simp (disch := decide) only [m152,m151,m150,m148,m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ex152 := GSRpc.RISCV64.execute_ori (prepared c.base 152 m152) _ (.Regidx 21) (.Regidx 21) 16 _
    (reg21 _ _ ((prepare_read (by decide)).trans src152)) (put21 _ _)
  let m153 := advanceRegister c.base 152 m152 .x21 (g.flags ||| 16#64)
  obtain ⟨h152,l153⟩ := l152.writeReg (j:=153) e .x21 (g.flags ||| 16#64) rfl (by decide) rfl ex152
  have r152 : Recorded c (event c.base 152) m152 m153 := h152.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.closeDone,g⟩) m153 :=
    r143 (r144 (r145 (r146 (r147 (r148 (r150 (r151 (r152 (.done _)))))))))
  have regs : registers c m153 (Edge.dst c.q ⟨.closeDone,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m153,m152,m151,m150,m148,m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m153,m152,m151,m150,m148,m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m153,m152,m151,m150,m148,m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m153,m152,m151,m150,m148,m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m153,m152,m151,m150,m148,m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m153,m152,m151,m150,m148,m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m153,⟨m153,seg,rfl⟩,f.more e l153.stable (delta151.same rfl),?_,l153.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) (agree.word ((c.buffers.pos c.q g)+16) (c.q.wire)) rfl
  · simp (disch := decide) only [m153,m152,m151,m150,m148,m147,m146,m145,m144,m143,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl

end Libp2p.QuicEmit.RISCV64
