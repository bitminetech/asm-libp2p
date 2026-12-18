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

theorem step_takeCall (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress c p s ⟨.takeCall h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l100 : Live c p s t 100 := f.live e pc
  let m100 := t
  have queue : g.queue = h::xs := ok.1
  have cond : ¬g.room ≤ 40 ∧ (writing c.q g h).enough := ok.2
  have reply : t.regs.get? .x10 = some (QEvent.status (writing c.q g h)) ∧ ((writing c.q g h).enough → loadWord p t (c.frame+128) = word (writing c.q g h).offset) := ans
  obtain ⟨status,receipt⟩ := reply
  have exreg : t.regs.get? .x23 = some (amount c.q g h) := ext
  have valid : Ready c.q g := e.valid _ _ path
  have md : Metadata (loadWord p t) c.buffers c.q g := fields e path (by exact True.intro) agree
  obtain ⟨headEq,headNe,head8,head16⟩ := headFacts valid queue
  have space : 32 ≤ g.room.toNat := by
    have he : ¬ g.room.toNat ≤ 40 := cond.1
    omega
  obtain ⟨shift0,payload⟩ := payloadMask valid e.stateAligned
  simp only [show (32 : Word) = 32#64 from rfl,show (7 : Word) = 7#64 from rfl] at shift0 payload
  have nonzero := notNull e valid (by omega)
  have lhs100 : m100.regs.get? .x10 = some ((QEvent.status (writing c.q g h))) := by
    simp (disch := decide) only [m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have br100 := branch100 e l100 lhs100
  dsimp only at br100
  have test100 : ¬((QEvent.status (writing c.q g h)) ≠ 0#64) := by simp [QReset.status,QEvent.status,cond.2]
  erw [if_neg test100] at br100
  let m101 := proceed c.base 100 m100
  obtain ⟨h100,l101⟩ := l100.fall (j:=101) e rfl br100
  have r100 : Recorded c (event c.base 100) m100 m101 := h100.recorded rfl
  have ptr101 : m101.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ok101 : c.readable (c.state+1504) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(stateField c.q 1504 (by decide) (by decide)),rfl⟩))⟩
  have read101 : loadWord p m101 (c.state+1504) = word c.q.events := by
    rw [sameRead p (show m101.mem = t.mem from rfl)]
    exact md.offset
  let m102 := advanceRegister c.base 101 m101 .x10 (word c.q.events)
  obtain ⟨h101,l102⟩ := l101.load (j:=102) (ptr:=c.state) (a:=c.state+1504) (word:=word c.q.events) e
    (.Regidx 25) (.Regidx 10) 1504 .x10 id rfl ok101 (alignRead e ok101) rfl
    (reg25 _ _ ((prepare_read (by decide)).trans ptr101))
    read101 put10 rfl (by decide) rfl
  have r101 : Recorded c (event c.base 101 (some (c.state+1504,8))) m101 m102 := by
    apply h101.recorded
    change event c.base 101 ((m101.regs.get? .x25).map (fun y => (y + (1504#64),8))) = _
    rw [ptr101]; rfl
  have lhs102 : m102.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have rhs102 : m102.regs.get? .x10 = some ((word c.q.events)) := by
    simp (disch := decide) only [m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ex102 := Observed.RISCV64.execute_add (prepared c.base 102 m102) _ (.Regidx 10) (.Regidx 25) (.Regidx 10) _ _
    (reg25 _ _ ((prepare_read (by decide)).trans lhs102)) (reg10 _ _ ((prepare_read (by decide)).trans rhs102)) (put10 _ _)
  let m103 := advanceRegister c.base 102 m102 .x10 (c.state + (word c.q.events))
  obtain ⟨h102,l103⟩ := l102.writeReg (j:=103) e .x10 (c.state + (word c.q.events)) rfl (by decide) rfl ex102
  have r102 : Recorded c (event c.base 102) m102 m103 := h102.recorded rfl
  have ptr103 : m103.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ok103 : c.readable (c.frame+128) 8 := ⟨rfl,.inl (.inl ⟨128,by decide,by decide,rfl⟩)⟩
  have read103 : loadWord p m103 (c.frame+128) = word g.pos := by
    rw [sameRead p (show m103.mem = t.mem from rfl)]
    exact receipt cond.2
  let m104 := advanceRegister c.base 103 m103 .x5 (word g.pos)
  obtain ⟨h103,l104⟩ := l103.load (j:=104) (ptr:=c.frame) (a:=c.frame+128) (word:=word g.pos) e
    (.Regidx 2) (.Regidx 5) 128 .x5 id rfl ok103 (alignRead e ok103) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr103))
    read103 put5 rfl (by decide) rfl
  have r103 : Recorded c (event c.base 103 (some (c.frame+128,8))) m103 m104 := by
    apply h103.recorded
    change event c.base 103 ((m103.regs.get? .x2).map (fun y => (y + (128#64),8))) = _
    rw [ptr103]; rfl
  have lhs104 : m104.regs.get? .x10 = some ((c.state + (word c.q.events))) := by
    simp (disch := decide) only [m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have rhs104 : m104.regs.get? .x5 = some ((word g.pos)) := by
    simp (disch := decide) only [m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ex104 := Observed.RISCV64.execute_add (prepared c.base 104 m104) _ (.Regidx 5) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs104)) (reg5 _ _ ((prepare_read (by decide)).trans rhs104)) (put10 _ _)
  let m105 := advanceRegister c.base 104 m104 .x10 ((c.state + (word c.q.events)) + (word g.pos))
  obtain ⟨h104,l105⟩ := l104.writeReg (j:=105) e .x10 ((c.state + (word c.q.events)) + (word g.pos)) rfl (by decide) rfl ex104
  have r104 : Recorded c (event c.base 104) m104 m105 := h104.recorded rfl
  let m107 := redirect c.base 105 107 m105
  obtain ⟨h105,l107⟩ := jump105 e l105
  have r105 : Recorded c (event c.base 105) m105 m107 := h105.recorded rfl
  have lhs107 : m107.regs.get? .x10 = some (((c.state + (word c.q.events)) + (word g.pos))) := by
    simp (disch := decide) only [m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have br107 := branch107 e l107 lhs107
  dsimp only at br107
  have test107 : ¬(((c.state + (word c.q.events)) + (word g.pos)) = 0#64) := by simpa [Addresses.pos,Addresses.events,Call.buffers,BitVec.add_assoc,QEvent.Reservation.offset,Cursor.pos,opening,writing,closing,QRoom.headerBytes] using nonzero
  erw [if_neg test107] at br107
  let m108 := proceed c.base 107 m107
  obtain ⟨h107,l108⟩ := l107.fall (j:=108) e rfl br107
  have r107 : Recorded c (event c.base 107) m107 m108 := h107.recorded rfl
  have src108 : m108.regs.get? .x10 = some (((c.state + (word c.q.events)) + (word g.pos))) := by
    simp (disch := decide) only [m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ex108 := Observed.RISCV64.execute_addi (prepared c.base 108 m108) _ (.Regidx 10) (.Regidx 19) 0 _
    (reg10 _ _ ((prepare_read (by decide)).trans src108)) (put19 _ _)
  let m109 := advanceRegister c.base 108 m108 .x19 (((c.state + (word c.q.events)) + (word g.pos)) + 0#64)
  obtain ⟨h108,l109⟩ := l108.writeReg (j:=109) e .x19 (((c.state + (word c.q.events)) + (word g.pos)) + 0#64) rfl (by decide) rfl ex108
  have r108 : Recorded c (event c.base 108) m108 m109 := h108.recorded rfl
  have ptr109 : m109.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val109 : m109.regs.get? .x22 = some (c.q.wire) := by
    simp (disch := decide) only [m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  let m110 := storeAdvanced p c.base 109 m109 ((c.buffers.pos c.q g)+16) (c.q.wire)
  have ok109 : c.writable ((c.buffers.pos c.q g)+16) := .inr (.inr ⟨_,(recordField valid 16 (by decide) (by omega)),by simp [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h109,l110⟩ := l109.store (j:=110) (word:=c.q.wire) (ptr:=(c.buffers.pos c.q g)) (a:=(c.buffers.pos c.q g)+16) e
    (.Regidx 22) (.Regidx 19) 16 rfl ok109 (alignWrite e ok109) rfl
    (reg19 _ _ ((prepare_read (by decide)).trans ptr109))
    (reg22 _ _ ((prepare_read (by decide)).trans val109)) rfl
  have r109 : Recorded c (event c.base 109 (some ((c.buffers.pos c.q g)+16,8))) m109 m110 := by
    apply h109.recorded
    change event c.base 109 ((m109.regs.get? .x19).map (fun y => (y + (16#64),8))) = _
    rw [ptr109]; rfl
  have prior109 : Delta p c.rest t m109 := (Delta.refl p c.rest t).same rfl
  have delta109 : Delta p c.rest t m110 :=
    (Delta.set e prior109 ok109 (by intro a ha; apply Or.inr; apply Or.inl; apply statePart e (recordField valid 16 (by decide) (by omega)); simpa [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using ha) (c.q.wire)).same rfl
  have ptr110 : m110.regs.get? .x19 = some ((c.buffers.pos c.q g)) := by
    simp (disch := decide) only [m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val110 : m110.regs.get? .x23 = some (amount c.q g h) := by
    simp (disch := decide) only [m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  let m111 := storeAdvanced p c.base 110 m110 ((c.buffers.pos c.q g)+24) (amount c.q g h)
  have ok110 : c.writable ((c.buffers.pos c.q g)+24) := .inr (.inr ⟨_,(recordField valid 24 (by decide) (by omega)),by simp [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h110,l111⟩ := l110.store (j:=111) (word:=amount c.q g h) (ptr:=(c.buffers.pos c.q g)) (a:=(c.buffers.pos c.q g)+24) e
    (.Regidx 23) (.Regidx 19) 24 rfl ok110 (alignWrite e ok110) rfl
    (reg19 _ _ ((prepare_read (by decide)).trans ptr110))
    (reg23 _ _ ((prepare_read (by decide)).trans val110)) rfl
  have r110 : Recorded c (event c.base 110 (some ((c.buffers.pos c.q g)+24,8))) m110 m111 := by
    apply h110.recorded
    change event c.base 110 ((m110.regs.get? .x19).map (fun y => (y + (24#64),8))) = _
    rw [ptr110]; rfl
  have prior110 : Delta p c.rest t m110 := delta109.same rfl
  have delta110 : Delta p c.rest t m111 :=
    (Delta.set e prior110 ok110 (by intro a ha; apply Or.inr; apply Or.inl; apply statePart e (recordField valid 24 (by decide) (by omega)); simpa [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using ha) (amount c.q g h)).same rfl
  have src111 : m111.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ex111 := Observed.RISCV64.execute_addi (prepared c.base 111 m111) _ (.Regidx 18) (.Regidx 10) 0 _
    (reg18 _ _ ((prepare_read (by decide)).trans src111)) (put10 _ _)
  let m112 := advanceRegister c.base 111 m111 .x10 ((c.buffers.stream c.q) + 0#64)
  obtain ⟨h111,l112⟩ := l111.writeReg (j:=112) e .x10 ((c.buffers.stream c.q) + 0#64) rfl (by decide) rfl ex111
  have r111 : Recorded c (event c.base 111) m111 m112 := h111.recorded rfl
  have src112 : m112.regs.get? .x19 = some ((((c.state + (word c.q.events)) + (word g.pos)) + 0#64)) := by
    simp (disch := decide) only [m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ex112 := Observed.RISCV64.execute_addi (prepared c.base 112 m112) _ (.Regidx 19) (.Regidx 11) 32 _
    (reg19 _ _ ((prepare_read (by decide)).trans src112)) (put11 _ _)
  let m113 := advanceRegister c.base 112 m112 .x11 ((((c.state + (word c.q.events)) + (word g.pos)) + 0#64) + 32#64)
  obtain ⟨h112,l113⟩ := l112.writeReg (j:=113) e .x11 ((((c.state + (word c.q.events)) + (word g.pos)) + 0#64) + 32#64) rfl (by decide) rfl ex112
  have r112 : Recorded c (event c.base 112) m112 m113 := h112.recorded rfl
  have src113 : m113.regs.get? .x23 = some ((amount c.q g h)) := by
    simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ex113 := Observed.RISCV64.execute_addi (prepared c.base 113 m113) _ (.Regidx 23) (.Regidx 12) 0 _
    (reg23 _ _ ((prepare_read (by decide)).trans src113)) (put12 _ _)
  let m114 := advanceRegister c.base 113 m113 .x12 ((amount c.q g h) + 0#64)
  obtain ⟨h113,l114⟩ := l113.writeReg (j:=114) e .x12 ((amount c.q g h) + 0#64) rfl (by decide) rfl ex113
  have r113 : Recorded c (event c.base 113) m113 m114 := h113.recorded rfl
  have ptr114 : m114.regs.get? .x10 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ok114 : c.readable ((c.buffers.stream c.q)+88) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(streamField c.q 88 (by decide) (by decide)),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read114 : loadWord p m114 ((c.buffers.stream c.q)+88) = g.head := by
    rw [sameRead p (show m114.mem = m111.mem from rfl)]
    erw [sameRead p (show m111.mem = (storeWord p m110 ((c.buffers.pos c.q g)+24) (amount c.q g h)).mem from rfl),afterPayload e _ _ valid 24 (by omega) (by decide)]
    erw [sameRead p (show m110.mem = (storeWord p m109 ((c.buffers.pos c.q g)+16) (c.q.wire)).mem from rfl),afterPayload e _ _ valid 16 (by omega) (by decide)]
    rw [sameRead p (show m109.mem = t.mem from rfl)]
    exact md.head
  let m115 := advanceRegister c.base 114 m114 .x5 (g.head)
  obtain ⟨h114,l115⟩ := l114.load (j:=115) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+88) (word:=g.head) e
    (.Regidx 10) (.Regidx 5) 88 .x5 id rfl ok114 (alignRead e ok114) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans ptr114))
    read114 put5 rfl (by decide) rfl
  have r114 : Recorded c (event c.base 114 (some ((c.buffers.stream c.q)+88,8))) m114 m115 := by
    apply h114.recorded
    change event c.base 114 ((m114.regs.get? .x10).map (fun y => (y + (88#64),8))) = _
    rw [ptr114]; rfl
  have lhs115 : m115.regs.get? .x10 = some (((c.buffers.stream c.q) + 0#64)) := by
    simp (disch := decide) only [m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have rhs115 : m115.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ex115 := Observed.RISCV64.execute_sub (prepared c.base 115 m115) _ (.Regidx 25) (.Regidx 10) (.Regidx 10) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs115)) (reg25 _ _ ((prepare_read (by decide)).trans rhs115)) (put10 _ _)
  let m116 := advanceRegister c.base 115 m115 .x10 (((c.buffers.stream c.q) + 0#64) - c.state)
  obtain ⟨h115,l116⟩ := l115.writeReg (j:=116) e .x10 (((c.buffers.stream c.q) + 0#64) - c.state) rfl (by decide) rfl ex115
  have r115 : Recorded c (event c.base 115) m115 m116 := h115.recorded rfl
  have src116 : m116.regs.get? .x11 = some (((((c.state + (word c.q.events)) + (word g.pos)) + 0#64) + 32#64)) := by
    simp (disch := decide) only [m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ex116 := ShellSize.RISCV64.execute_andi (prepared c.base 116 m116) _ (.Regidx 11) (.Regidx 6) 7 _
    (reg11 _ _ ((prepare_read (by decide)).trans src116)) (put6 _ _)
  let m117 := advanceRegister c.base 116 m116 .x6 (((((c.state + (word c.q.events)) + (word g.pos)) + 0#64) + 32#64) &&& 7#64)
  obtain ⟨h116,l117⟩ := l116.writeReg (j:=117) e .x6 (((((c.state + (word c.q.events)) + (word g.pos)) + 0#64) + 32#64) &&& 7#64) rfl (by decide) rfl ex116
  have r116 : Recorded c (event c.base 116) m116 m117 := h116.recorded rfl
  have ptr117 : m117.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val117 : m117.regs.get? .x5 = some (h.heap.offset) := by
    simp (disch := decide) only [m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status,headEq] <;> rfl
  let m118 := storeAdvanced p c.base 117 m117 (c.frame+112) (h.heap.offset)
  have ok117 : c.writable (c.frame+112) := .inl ⟨112,by decide,by decide,rfl⟩
  obtain ⟨h117,l118⟩ := l117.store (j:=118) (word:=h.heap.offset) (ptr:=c.frame) (a:=c.frame+112) e
    (.Regidx 5) (.Regidx 2) 112 rfl ok117 (alignWrite e ok117) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr117))
    (reg5 _ _ ((prepare_read (by decide)).trans val117)) rfl
  have r117 : Recorded c (event c.base 117 (some (c.frame+112,8))) m117 m118 := by
    apply h117.recorded
    change event c.base 117 ((m117.regs.get? .x2).map (fun y => (y + (112#64),8))) = _
    rw [ptr117]; rfl
  have prior117 : Delta p c.rest t m117 := delta110.same rfl
  have delta117 : Delta p c.rest t m118 :=
    (Delta.set e prior117 ok117 (tailWord c 112 (by decide) (by decide)) (h.heap.offset)).same rfl
  have ptr118 : m118.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val118 : m118.regs.get? .x12 = some (amount c.q g h) := by
    simp (disch := decide) only [m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  let m119 := storeAdvanced p c.base 118 m118 (c.frame+120) (amount c.q g h)
  have ok118 : c.writable (c.frame+120) := .inl ⟨120,by decide,by decide,rfl⟩
  obtain ⟨h118,l119⟩ := l118.store (j:=119) (word:=amount c.q g h) (ptr:=c.frame) (a:=c.frame+120) e
    (.Regidx 12) (.Regidx 2) 120 rfl ok118 (alignWrite e ok118) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr118))
    (reg12 _ _ ((prepare_read (by decide)).trans val118)) rfl
  have r118 : Recorded c (event c.base 118 (some (c.frame+120,8))) m118 m119 := by
    apply h118.recorded
    change event c.base 118 ((m118.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr118]; rfl
  have prior118 : Delta p c.rest t m118 := delta117.same rfl
  have delta118 : Delta p c.rest t m119 :=
    (Delta.set e prior118 ok118 (tailWord c 120 (by decide) (by decide)) (amount c.q g h)).same rfl
  have ptr119 : m119.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val119 : m119.regs.get? .x10 = some (word c.q.slot) := by
    simp (disch := decide) only [m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status,Addresses.stream,Call.buffers,removeState] <;> rfl
  let m120 := storeAdvanced p c.base 119 m119 (c.frame+128) (word c.q.slot)
  have ok119 : c.writable (c.frame+128) := .inl ⟨128,by decide,by decide,rfl⟩
  obtain ⟨h119,l120⟩ := l119.store (j:=120) (word:=word c.q.slot) (ptr:=c.frame) (a:=c.frame+128) e
    (.Regidx 10) (.Regidx 2) 128 rfl ok119 (alignWrite e ok119) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr119))
    (reg10 _ _ ((prepare_read (by decide)).trans val119)) rfl
  have r119 : Recorded c (event c.base 119 (some (c.frame+128,8))) m119 m120 := by
    apply h119.recorded
    change event c.base 119 ((m119.regs.get? .x2).map (fun y => (y + (128#64),8))) = _
    rw [ptr119]; rfl
  have prior119 : Delta p c.rest t m119 := delta118.same rfl
  have delta119 : Delta p c.rest t m120 :=
    (Delta.set e prior119 ok119 (tailWord c 128 (by decide) (by decide)) (word c.q.slot)).same rfl
  have ptr120 : m120.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val120 : m120.regs.get? .x6 = some (0) := by
    simp (disch := decide) only [m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status,BitVec.add_assoc,shift0] <;> rfl
  let m121 := storeAdvanced p c.base 120 m120 (c.frame+136) (0)
  have ok120 : c.writable (c.frame+136) := .inl ⟨136,by decide,by decide,rfl⟩
  obtain ⟨h120,l121⟩ := l120.store (j:=121) (word:=0) (ptr:=c.frame) (a:=c.frame+136) e
    (.Regidx 6) (.Regidx 2) 136 rfl ok120 (alignWrite e ok120) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr120))
    (reg6 _ _ ((prepare_read (by decide)).trans val120)) rfl
  have r120 : Recorded c (event c.base 120 (some (c.frame+136,8))) m120 m121 := by
    apply h120.recorded
    change event c.base 120 ((m120.regs.get? .x2).map (fun y => (y + (136#64),8))) = _
    rw [ptr120]; rfl
  have prior120 : Delta p c.rest t m120 := delta119.same rfl
  have delta120 : Delta p c.rest t m121 :=
    (Delta.set e prior120 ok120 (tailWord c 136 (by decide) (by decide)) (0)).same rfl
  have src121 : m121.regs.get? .x11 = some (((((c.state + (word c.q.events)) + (word g.pos)) + 0#64) + 32#64)) := by
    simp (disch := decide) only [m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ex121 := ShellSize.RISCV64.execute_andi (prepared c.base 121 m121) _ (.Regidx 11) (.Regidx 12) 4088 _
    (reg11 _ _ ((prepare_read (by decide)).trans src121)) (put12 _ _)
  let m122 := advanceRegister c.base 121 m121 .x12 (((((c.state + (word c.q.events)) + (word g.pos)) + 0#64) + 32#64) &&& 18446744073709551608#64)
  obtain ⟨h121,l122⟩ := l121.writeReg (j:=122) e .x12 (((((c.state + (word c.q.events)) + (word g.pos)) + 0#64) + 32#64) &&& 18446744073709551608#64) rfl (by decide) rfl ex121
  have r121 : Recorded c (event c.base 121) m121 m122 := h121.recorded rfl
  have src122 : m122.regs.get? .x25 = some (c.state) := by
    simp (disch := decide) only [m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ex122 := Observed.RISCV64.execute_addi (prepared c.base 122 m122) _ (.Regidx 25) (.Regidx 10) 0 _
    (reg25 _ _ ((prepare_read (by decide)).trans src122)) (put10 _ _)
  let m123 := advanceRegister c.base 122 m122 .x10 (c.state + 0#64)
  obtain ⟨h122,l123⟩ := l122.writeReg (j:=123) e .x10 (c.state + 0#64) rfl (by decide) rfl ex122
  have r122 : Recorded c (event c.base 122) m122 m123 := h122.recorded rfl
  have src123 : m123.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m123,m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
  have ex123 := Observed.RISCV64.execute_addi (prepared c.base 123 m123) _ (.Regidx 2) (.Regidx 11) 112 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src123)) (put11 _ _)
  let m124 := advanceRegister c.base 123 m123 .x11 (c.frame + 112#64)
  obtain ⟨h123,l124⟩ := l123.writeReg (j:=124) e .x11 (c.frame + 112#64) rfl (by decide) rfl ex123
  have r123 : Recorded c (event c.base 123) m123 m124 := h123.recorded rfl
  let m125 := enterD124 c.base m124
  obtain ⟨h124,st⟩ := transferD124 e l124
  have r124 : Recorded c (event c.base 124) m124 m125 := h124.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.takeCall h xs,g⟩) m125 :=
    r100 (r101 (r102 (r103 (r104 (r105 (r107 (r108 (r109 (r110 (r111 (r112 (r113 (r114 (r115 (r116 (r117 (r118 (r119 (r120 (r121 (r122 (r123 (r124 (.done _))))))))))))))))))))))))
  have regs : registers c m125 (Edge.dst c.q ⟨.takeCall h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD124_other,sp,k9,k18,k20,k21,k22,k25,exreg,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD124_other,sp,k9,k18,k20,k21,k22,k25,exreg,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD124_other,sp,k9,k18,k20,k21,k22,k25,exreg,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD124_other,sp,k9,k18,k20,k21,k22,k25,exreg,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD124_other,sp,k9,k18,k20,k21,k22,k25,exreg,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD124_other,sp,k9,k18,k20,k21,k22,k25,exreg,status,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD124_other,sp,k9,k18,k20,k21,k22,k25,exreg,status,Edge.dst,opened,bump,afterWrite] <;> rfl
  have args : Args (c.instanceAt ⟨.takeCall h xs,g⟩ (Job.consume (writing c.q g h) (take c.q g h))) m125 := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · change (enterD124 c.base m124).regs.get? .x1 = some (c.base+500)
      rw [enterD124,read_put_other _ _ _ _ (by decide),read_put,linkD124]
    · change m125.regs.get? .x2 = some c.frame
      simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD124_other,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
    · change m125.regs.get? .x10 = some (c.state)
      simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD124_other,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
    · change m125.regs.get? .x11 = some (c.frame+112)
      simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD124_other,sp,k9,k18,k20,k21,k22,k25,exreg,status] <;> rfl
    · intro a ha
      have hdest : some (c.state+word c.q.events+word g.pos+32) = some a := by simpa [third,Invocation.third,Call.instanceAt,context,Call.buffers,BitVec.add_assoc,Addresses.body,Addresses.events,writing,QEvent.Reservation.offset,Cursor.pos,QRoom.headerBytes] using ha
      cases Option.some.inj hdest
      simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,m117,m116,m115,m114,m113,m112,m111,m110,m109,m108,m107,m105,m104,m103,m102,m101,m100,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,enterD124_other,sp,k9,k18,k20,k21,k22,k25,exreg,status,BitVec.add_assoc,payload] <;> rfl
  have readBack112 : loadWord p m125 (c.frame+112) = h.heap.offset := by
    erw [sameRead p (show m125.mem = (storeWord p m120 (c.frame+136) (0)).mem from rfl),stackAfter e _ _ ok120 112 136 (by decide) (by decide) rfl]
    erw [sameRead p (show m120.mem = (storeWord p m119 (c.frame+128) (word c.q.slot)).mem from rfl),stackAfter e _ _ ok119 112 128 (by decide) (by decide) rfl]
    erw [sameRead p (show m119.mem = (storeWord p m118 (c.frame+120) (amount c.q g h)).mem from rfl),stackAfter e _ _ ok118 112 120 (by decide) (by decide) rfl]
    rw [sameRead p (show m118.mem = (storeWord p m117 (c.frame+112) (h.heap.offset)).mem from rfl)]
    exact latest e m117 ok117 (h.heap.offset)
  have readBack120 : loadWord p m125 (c.frame+120) = amount c.q g h := by
    erw [sameRead p (show m125.mem = (storeWord p m120 (c.frame+136) (0)).mem from rfl),stackAfter e _ _ ok120 120 136 (by decide) (by decide) rfl]
    erw [sameRead p (show m120.mem = (storeWord p m119 (c.frame+128) (word c.q.slot)).mem from rfl),stackAfter e _ _ ok119 120 128 (by decide) (by decide) rfl]
    rw [sameRead p (show m119.mem = (storeWord p m118 (c.frame+120) (amount c.q g h)).mem from rfl)]
    exact latest e m118 ok118 (amount c.q g h)
  have readBack128 : loadWord p m125 (c.frame+128) = word c.q.slot := by
    erw [sameRead p (show m125.mem = (storeWord p m120 (c.frame+136) (0)).mem from rfl),stackAfter e _ _ ok120 128 136 (by decide) (by decide) rfl]
    rw [sameRead p (show m120.mem = (storeWord p m119 (c.frame+128) (word c.q.slot)).mem from rfl)]
    exact latest e m119 ok119 (word c.q.slot)
  have readBack136 : loadWord p m125 (c.frame+136) = 0 := by
    rw [sameRead p (show m125.mem = (storeWord p m120 (c.frame+136) (0)).mem from rfl)]
    exact latest e m120 ok120 (0)
  have pack : packed (c.instanceAt ⟨.takeCall h xs,g⟩ (Job.consume (writing c.q g h) (take c.q g h))) (loadWord p m125) (second (c.instanceAt ⟨.takeCall h xs,g⟩ (Job.consume (writing c.q g h) (take c.q g h)))) := by
    simpa [packed,Call.instanceAt,context,second,Call.buffers,BitVec.add_assoc,reset,opening,closing,take,writing] using (show loadWord p m125 (c.frame+112) = h.heap.offset ∧ loadWord p m125 (c.frame+120) = amount c.q g h ∧ loadWord p m125 (c.frame+128) = word c.q.slot ∧ loadWord p m125 (c.frame+136) = 0 from ⟨readBack112,readBack120,readBack128,readBack136⟩)
  have frameOut : Frame c p s m125 := f.more e st (delta120.same rfl)
  have same : Agree p c.scratch (beforeCall c p s rs ⟨.takeCall h xs,g⟩) m125 := by
    rw [modelCall c p s rs _ (Job.consume (writing c.q g h) (take c.q g h)) ok rfl]
    exact Delta.same (P:=c.scratch) ((((((agree.word ((c.buffers.pos c.q g)+16) (c.q.wire)).word ((c.buffers.pos c.q g)+24) (amount c.q g h)).localStore (localWord e 112 (by decide) (by decide)) (h.heap.offset)).localStore (localWord e 120 (by decide) (by decide)) (amount c.q g h)).localStore (localWord e 128 (by decide) (by decide)) (word c.q.slot)).localStore (localWord e 136 (by decide) (by decide)) (0)) rfl
  obtain ⟨u,call,next⟩ := continueCall e path ok (j:=(Job.consume (writing c.q g h) (take c.q g h))) rfl frameOut regs args pack same
  exact ⟨u,⟨m125,seg,call⟩,next⟩

end Libp2p.QuicEmit.RISCV64
