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

theorem step_advance (e : Boundary c p s) (g : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress c p s ⟨.advance h xs,g⟩ := by
  intro rs path ok t inv
  obtain ⟨f,agree,pc,sp,cur,ans⟩ := inv
  obtain ⟨k9,k18,k20,k21,k22,k25,ext⟩ := cur
  have l125 : Live c p s t 125 := f.live e pc
  let m125 := t
  have queue : g.queue = h::xs := ok.1
  have cond : ¬g.room ≤ 40 ∧ (writing c.q g h).enough := ok.2
  have exreg : t.regs.get? .x23 = some (amount c.q g h) := ext
  have valid : Ready c.q g := e.valid _ _ path
  have pending := e.view.pending _ g h xs path
  have oldFlight := readState e agree _ (streamField c.q 360 (by decide) (by decide))
  simp only [word,BitVec.ofNat_add,←BitVec.add_assoc] at oldFlight
  have flight : loadWord p t (c.buffers.stream c.q+360) = g.flight := oldFlight.trans pending
  have ptr125 : m125.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ok125 : c.readable (c.frame+120) 8 := ⟨rfl,.inl (.inl ⟨120,by decide,by decide,rfl⟩)⟩
  have read125 : loadWord p m125 (c.frame+120) = loadWord p t (c.frame+120) := by
    rfl
  let m126 := advanceRegister c.base 125 m125 .x10 (loadWord p t (c.frame+120))
  obtain ⟨h125,l126⟩ := l125.load (j:=126) (ptr:=c.frame) (a:=c.frame+120) (word:=loadWord p t (c.frame+120)) e
    (.Regidx 2) (.Regidx 10) 120 .x10 id rfl ok125 (alignRead e ok125) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr125))
    read125 put10 rfl (by decide) rfl
  have r125 : Recorded c (event c.base 125 (some (c.frame+120,8))) m125 m126 := by
    apply h125.recorded
    change event c.base 125 ((m125.regs.get? .x2).map (fun y => (y + (120#64),8))) = _
    rw [ptr125]; rfl
  have ptr126 : m126.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m126,m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ok126 : c.readable ((c.buffers.stream c.q)+360) 8 := ⟨rfl,.inl (.inr (.inr ⟨_,(streamField c.q 360 (by decide) (by decide)),by simp [Call.buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩))⟩
  have read126 : loadWord p m126 ((c.buffers.stream c.q)+360) = g.flight := by
    rw [sameRead p (show m126.mem = t.mem from rfl)]
    exact flight
  let m127 := advanceRegister c.base 126 m126 .x5 (g.flight)
  obtain ⟨h126,l127⟩ := l126.load (j:=127) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+360) (word:=g.flight) e
    (.Regidx 18) (.Regidx 5) 360 .x5 id rfl ok126 (alignRead e ok126) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr126))
    read126 put5 rfl (by decide) rfl
  have r126 : Recorded c (event c.base 126 (some ((c.buffers.stream c.q)+360,8))) m126 m127 := by
    apply h126.recorded
    change event c.base 126 ((m126.regs.get? .x18).map (fun y => (y + (360#64),8))) = _
    rw [ptr126]; rfl
  have lhs127 : m127.regs.get? .x5 = some ((g.flight)) := by
    simp (disch := decide) only [m127,m126,m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have rhs127 : m127.regs.get? .x23 = some ((amount c.q g h)) := by
    simp (disch := decide) only [m127,m126,m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  have ex127 := Observed.RISCV64.execute_add (prepared c.base 127 m127) _ (.Regidx 23) (.Regidx 5) (.Regidx 5) _ _
    (reg5 _ _ ((prepare_read (by decide)).trans lhs127)) (reg23 _ _ ((prepare_read (by decide)).trans rhs127)) (put5 _ _)
  let m128 := advanceRegister c.base 127 m127 .x5 ((g.flight) + (amount c.q g h))
  obtain ⟨h127,l128⟩ := l127.writeReg (j:=128) e .x5 ((g.flight) + (amount c.q g h)) rfl (by decide) rfl ex127
  have r127 : Recorded c (event c.base 127) m127 m128 := h127.recorded rfl
  have ptr128 : m128.regs.get? .x18 = some ((c.buffers.stream c.q)) := by
    simp (disch := decide) only [m128,m127,m126,m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Addresses.pos,Addresses.events,Addresses.stream,Call.buffers,word,Cursor.pos,BitVec.add_assoc,BitVec.ofNat_add] <;> rfl
  have val128 : m128.regs.get? .x5 = some (g.flight + amount c.q g h) := by
    simp (disch := decide) only [m128,m127,m126,m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl
  let m129 := storeAdvanced p c.base 128 m128 ((c.buffers.stream c.q)+360) (g.flight + amount c.q g h)
  have ok128 : c.writable ((c.buffers.stream c.q)+360) := .inr (.inr ⟨_,(streamField c.q 360 (by decide) (by decide)),by simp [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  obtain ⟨h128,l129⟩ := l128.store (j:=129) (word:=g.flight + amount c.q g h) (ptr:=(c.buffers.stream c.q)) (a:=(c.buffers.stream c.q)+360) e
    (.Regidx 5) (.Regidx 18) 360 rfl ok128 (alignWrite e ok128) rfl
    (reg18 _ _ ((prepare_read (by decide)).trans ptr128))
    (reg5 _ _ ((prepare_read (by decide)).trans val128)) rfl
  have r128 : Recorded c (event c.base 128 (some ((c.buffers.stream c.q)+360,8))) m128 m129 := by
    apply h128.recorded
    change event c.base 128 ((m128.regs.get? .x18).map (fun y => (y + (360#64),8))) = _
    rw [ptr128]; rfl
  have prior128 : Delta p c.rest t m128 := (Delta.refl p c.rest t).same rfl
  have delta128 : Delta p c.rest t m129 :=
    (Delta.set e prior128 ok128 (by intro a ha; apply Or.inr; apply Or.inl; apply statePart e (streamField c.q 360 (by decide) (by decide)); simpa [Call.buffers,Addresses.pos,Addresses.events,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using ha) (g.flight + amount c.q g h)).same rfl
  let m63 := redirect c.base 129 63 m129
  obtain ⟨h129,l63⟩ := jump129 e l129
  have r129 : Recorded c (event c.base 129) m129 m63 := h129.recorded rfl
  have seg : Segment c.base c.caller t (traceAt c.base c.state c.frame c.request c.actions c.q ⟨.advance h xs,g⟩) m63 :=
    r125 (r126 (r127 (r128 (r129 (.done _)))))
  have regs : registers c m63 (Edge.dst c.q ⟨.advance h xs,g⟩) := by
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,True.intro⟩
    · simp (disch := decide) only [m63,m129,m128,m127,m126,m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m63,m129,m128,m127,m126,m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m63,m129,m128,m127,m126,m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m63,m129,m128,m127,m126,m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m63,m129,m128,m127,m126,m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
    · simp (disch := decide) only [m63,m129,m128,m127,m126,m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg,Edge.dst,opened,bump,afterWrite] <;> rfl
  refine ⟨m63,⟨m63,seg,rfl⟩,f.more e l63.stable (delta128.same rfl),?_,l63.pc,?_,regs,True.intro⟩
  · rw [modelMove c p s _ _ ok rfl]
    exact Delta.same (P:=c.scratch) (agree.word ((c.buffers.stream c.q)+360) (g.flight + amount c.q g h)) rfl
  · simp (disch := decide) only [m63,m129,m128,m127,m126,m125,advance_known,advance_other,store_other,proceeded,redirected,BitVec.add_zero,sp,k9,k18,k20,k21,k22,k25,exreg] <;> rfl

end Libp2p.QuicEmit.RISCV64
