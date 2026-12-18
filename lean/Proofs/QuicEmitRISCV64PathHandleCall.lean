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

theorem step_handleCall (e : Boundary c p s) (g : Cursor) :
    Progress c p s ⟨.handleCall,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l43 : Live c p s t 43 := f.live e pc
  let m43 := t
  have cond : (opening g).enough := ok
  have reply : t.regs.get? .x10 = some (QEvent.status (opening g)) ∧ ((opening g).enough → loadWord p t (c.frame+128) = word (opening g).offset) := ans
  obtain ⟨status,receipt⟩ := reply
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path (by exact True.intro) agree
  have space : 32 ≤ g.room.toNat := reserveSize valid (r:=(opening g)) rfl cond
  have nonzero := notNull e valid (by omega)
  have lhs43 : m43.regs.get? .x10 = some ((QEvent.status (opening g))) := by
    simp (disch := decide) only [m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have br43 := branch43 e l43 lhs43
  dsimp only at br43
  have test43 : ¬((QEvent.status (opening g)) ≠ 0#64) := by simp [QReset.status,QEvent.status,cond]
  erw [if_neg test43] at br43
  let m44 := proceed c.base 43 m43
  obtain ⟨h43,l44⟩ := l43.fall (j:=44) e rfl br43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have ptr44 : m44.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ok44 : c.readable (c.state+1504) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(stateField c.q 1504 (by decide) (by decide)),rfl⟩))⟩
  have read44 : loadWord p m44 (c.state+1504) = word c.q.events := by
    rw [sameRead p (show m44.mem = t.mem from rfl)]
    exact md.offset
  let m45 := advanceRegister c.base 44 m44 .x10 (word c.q.events)
  obtain ⟨h44,l45⟩ := l44.load (j:=45) (ptr:=c.state) (a:=c.state+1504) (word:=word c.q.events) e
    (.Regidx 25) (.Regidx 10) 1504 .x10 id rfl ok44 (alignRead e ok44) rfl
    (reg25 _ _ ((prepare_read (by decide)).trans ptr44))
    read44 put10 rfl (by decide) rfl
  have r44 : Recorded c (event c.base 44 (some (c.state+1504,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x25).map (fun y => (y + (1504#64),8))) = _
    rw [ptr44]; rfl
  have lhs45 : m45.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have rhs45 : m45.regs.get? .x10 = some ((word c.q.events)) := by
    simp (disch := decide) only [m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ex45 := Observed.RISCV64.execute_add (prepared c.base 45 m45) _ (.Regidx 10) (.Regidx 25) (.Regidx 10) _ _
    (reg25 _ _ ((prepare_read (by decide)).trans lhs45)) (reg10 _ _ ((prepare_read (by decide)).trans rhs45)) (put10 _ _)
  let m46 := advanceRegister c.base 45 m45 .x10 (c.state + (word c.q.events))
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x10 (c.state + (word c.q.events)) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have ptr46 : m46.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ok46 : c.readable (c.frame+128) 8 := ⟨rfl,.inl (.inl ⟨128,by decide,by decide,rfl⟩)⟩
  have read46 : loadWord p m46 (c.frame+128) = word g.pos := by
    rw [sameRead p (show m46.mem = t.mem from rfl)]
    exact receipt cond
  let m47 := advanceRegister c.base 46 m46 .x5 (word g.pos)
  obtain ⟨h46,l47⟩ := l46.load (j:=47) (ptr:=c.frame) (a:=c.frame+128) (word:=word g.pos) e
    (.Regidx 2) (.Regidx 5) 128 .x5 id rfl ok46 (alignRead e ok46) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr46))
    read46 put5 rfl (by decide) rfl
  have r46 : Recorded c (event c.base 46 (some (c.frame+128,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x2).map (fun y => (y + (128#64),8))) = _
    rw [ptr46]; rfl
  have lhs47 : m47.regs.get? .x10 = some ((c.state + (word c.q.events))) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have rhs47 : m47.regs.get? .x5 = some ((word g.pos)) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ex47 := Observed.RISCV64.execute_add (prepared c.base 47 m47) _ (.Regidx 5) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs47)) (reg5 _ _ ((prepare_read (by decide)).trans rhs47)) (put10 _ _)
  let m48 := advanceRegister c.base 47 m47 .x10 ((c.state + (word c.q.events)) + (word g.pos))
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x10 ((c.state + (word c.q.events)) + (word g.pos)) rfl (by decide) rfl ex47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  let m50 := redirect c.base 48 50 m48
  obtain ⟨h48,l50⟩ := jump48 e l48
  have r48 : Recorded c (event c.base 48) m48 m50 := h48.recorded rfl
  have lhs50 : m50.regs.get? .x10 = some (((c.state + (word c.q.events)) + (word g.pos))) := by
    simp (disch := decide) only [m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have br50 := branch50 e l50 lhs50
  dsimp only at br50
  have test50 : ¬(((c.state + (word c.q.events)) + (word g.pos)) = 0#64) := by simpa [Addresses.pos,Addresses.events,Call.buffers,BitVec.add_assoc,QEvent.Reservation.offset,Cursor.pos,opening,writing,closing,QRoom.headerBytes] using nonzero
  erw [if_neg test50] at br50
  let m51 := proceed c.base 50 m50
  obtain ⟨h50,l51⟩ := l50.fall (j:=51) e rfl br50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have src51 : m51.regs.get? .x10 = some (((c.state + (word c.q.events)) + (word g.pos))) := by
    simp (disch := decide) only [m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ex51 := Observed.RISCV64.execute_addi (prepared c.base 51 m51) _ (.Regidx 10) (.Regidx 19) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src51)) (put19 _ _)
  let m52 := advanceRegister c.base 51 m51 .x19 (((c.state + (word c.q.events)) + (word g.pos)) + 0#64)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x19 (((c.state + (word c.q.events)) + (word g.pos)) + 0#64) rfl (by decide) rfl ex51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have ptr52 : m52.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val52 : m52.regs.get? .x9 = some (c.q.conn) := by
    simp (disch := decide) only [m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  let m53 := storeAdvanced p c.base 52 m52 ((c.buffers.pos c.q g)+16) (c.q.conn)
  have ok52 : c.writable ((c.buffers.pos c.q g)+16) := .inr (.inr ⟨_,(recordField valid 16 (by decide) (by omega)),by simp [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h52,l53⟩ := l52.store (j:=53) (word:=c.q.conn) (ptr:=(c.buffers.pos c.q g)) (a:=(c.buffers.pos c.q g)+16) e
    (.Regidx 9) (.Regidx 19) 16 rfl ok52 (alignWrite e ok52) rfl
    (reg19 _ _ ((prepare_read (by decide)).trans ptr52))
    (reg9 _ _ ((prepare_read (by decide)).trans val52)) rfl
  have r52 : Recorded c (event c.base 52 (some ((c.buffers.pos c.q g)+16,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x19).map (fun y => (y + (16#64),8))) = _
    rw [ptr52]; rfl
  have prior52 : Delta p c.rest t m52 := (Delta.refl p c.rest t).same rfl
  have delta52 : Delta p c.rest t m53 :=
    (Delta.set e prior52 ok52 (by intro a ha; apply Or.inr; apply Or.inl; apply statePart e (recordField valid 16 (by decide) (by omega)); simpa [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using ha) (c.q.conn)).same rfl
  have lhs53 : m53.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have rhs53 : m53.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ex53 := Observed.RISCV64.execute_sub (prepared c.base 53 m53) _ (.Regidx 25) (.Regidx 18) (.Regidx 5) _ _
    (reg18 _ _ ((prepare_read (by decide)).trans lhs53)) (reg25 _ _ ((prepare_read (by decide)).trans rhs53)) (put5 _ _)
  let m54 := advanceRegister c.base 53 m53 .x5 ((c.buffers.stream c.q) - c.state)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x5 ((c.buffers.stream c.q) - c.state) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have ptr54 : m54.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val54 : m54.regs.get? .x5 = some (word c.q.slot) := by
    simp (disch := decide) only [m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status,Addresses.stream,Call.buffers,removeState] <;> rfl
  let m55 := storeAdvanced p c.base 54 m54 (c.frame+112) (word c.q.slot)
  have ok54 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  obtain ⟨h54,l55⟩ := l54.store (j:=55) (word:=word c.q.slot) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 5) (.Regidx 2) 112 rfl ok54 (alignWrite e ok54) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr54))
    (reg5 _ _ ((prepare_read (by decide)).trans val54)) rfl
  have r54 : Recorded c (event c.base 54 (some (c.frame+112,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr54]; rfl
  have prior54 : Delta p c.rest t m54 := delta52.same rfl
  have delta54 : Delta p c.rest t m55 :=
    (Delta.set e prior54 ok54 (tailWord c 112 (by decide) (by decide)) (word c.q.slot)).same rfl
  have src55 : m55.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ex55 := Observed.RISCV64.execute_addi (prepared c.base 55 m55) _ (.Regidx 25) (.Regidx 10) 0 _
    (reg25 _ _ ((prepare_read (by decide)).trans src55)) (put10 _ _)
  let m56 := advanceRegister c.base 55 m55 .x10 (c.state + 0#64)
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x10 (c.state + 0#64) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  have src56 : m56.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ex56 := Observed.RISCV64.execute_addi (prepared c.base 56 m56) _ (.Regidx 2) (.Regidx 11) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src56)) (put11 _ _)
  let m57 := advanceRegister c.base 56 m56 .x11 (c.frame + 112#64)
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x11 (c.frame + 112#64) rfl (by decide) rfl ex56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have src57 : m57.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have ex57 := Observed.RISCV64.execute_addi (prepared c.base 57 m57) _ (.Regidx 2) (.Regidx 12) 120 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src57)) (put12 _ _)
  let m58 := advanceRegister c.base 57 m57 .x12 (c.frame + 120#64)
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x12 (c.frame + 120#64) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  let m59 := enterD58 c.base m58
  obtain ⟨h58,st⟩ := transferD58 e l58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.handleCall,g⟩) m59 :=
    r43 (r44 (r45 (r46 (r47 (r48 (r50 (r51 (r52 (r53 (r54 (r55 (r56 (r57 (r58 (.done _)))))))))))))))
  have regs : registers c m59 (Edge.dst c.q ⟨.handleCall,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD58_other,sp,k9,k18,k20,k21,k22,k25,status,Call.buffers,Addresses.pos,Addresses.events,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD58_other,sp,k9,k18,k20,k21,k22,k25,status,Call.buffers,Addresses.pos,Addresses.events,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD58_other,sp,k9,k18,k20,k21,k22,k25,status,Call.buffers,Addresses.pos,Addresses.events,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD58_other,sp,k9,k18,k20,k21,k22,k25,status,Call.buffers,Addresses.pos,Addresses.events,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD58_other,sp,k9,k18,k20,k21,k22,k25,status,Call.buffers,Addresses.pos,Addresses.events,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD58_other,sp,k9,k18,k20,k21,k22,k25,status,Call.buffers,Addresses.pos,Addresses.events,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD58_other,sp,k9,k18,k20,k21,k22,k25,status,Call.buffers,Addresses.pos,Addresses.events,Edge.dst,opened,bump,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.handleCall,g⟩ (Job.handle)) m59 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD58 c.base m58).regs.get? .x1 = some (c.base+236)
      rw [enterD58,read_put_other _ _ _ _ (by decide),read_put,linkD58]
    · change m59.regs.get? .x2 = some c.frame
      simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD58_other,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
    · change m59.regs.get? .x10 = some (c.state)
      simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD58_other,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
    · change m59.regs.get? .x11 = some (c.frame+112)
      simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD58_other,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
    · intro a ha
      have hdest : some (c.frame+120) = some a := by simpa [third,Invocation.third,Call.instanceAt,context,Call.buffers,BitVec.add_assoc,Addresses.body,Addresses.events,writing,QEvent.Reservation.offset,Cursor.pos,QRoom.headerBytes] using ha
      cases Option.some.inj hdest
      simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m48,m47,m46,m45,m44,m43,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD58_other,sp,k9,k18,k20,k21,k22,k25,status] <;> rfl
  have readBack112 : loadWord p m59 (c.frame+112) = word c.q.slot := by
    rw [sameRead p (show m59.mem = (storeWord p m54 (c.frame+112) (word c.q.slot)).mem from rfl),latest e _ ok54]
  have pack : packed (c.instanceAt ⟨.handleCall,g⟩ (Job.handle)) (loadWord p m59) (second (c.instanceAt ⟨.handleCall,g⟩ (Job.handle))) := by
    simpa [packed,Call.instanceAt,context,second,Call.buffers,BitVec.add_assoc,reset,opening,closing,take,writing] using (show loadWord p m59 (c.frame+112) = word c.q.slot from readBack112)
  have frameOut : Frame c p s m59 := f.more e st (delta54.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.handleCall,g⟩) m59 := by
    rw [modelCall c p s rs _ (Job.handle) ok rfl]
    exact Delta.same (P:=c.scratch) ((agree.word ((c.buffers.pos c.q g)+16) (c.q.conn)).localStore (localWord e 112 (by decide) (by decide)) (word c.q.slot)) rfl
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.handle)) rfl frameOut regs args pack same
  exact ⟨u,⟨m59,seg,call⟩,next⟩

end Libp2p.QuicEmit.RISCV64
