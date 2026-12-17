import Proofs.MuxEndFrameRISCV64Called
noncomputable section
namespace Libp2p.MuxEndFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg28 put28 reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem stepPlain (e : Boundary c p s) (live : c.q.live ≠ 0#64)
    (rst : c.q.flags &&& 8#64 = 0#64) (fin : c.q.flags &&& 4#64 = 0#64) :
    ∃ t, Segment c.base c.caller s (route c) t ∧ Miss c p s t := by
  have path : route c = pathPlain c := by simp [route,live,rst,fin]
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-16#12) input
  have adjust : c.stack + (-16#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := first.recorded rfl
  have sp1 : m1.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have val1 : m1.regs.get? .x1 = some c.caller := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.returnPtr
  let m2 := storeAdvanced p c.base 1 m1 c.frame c.caller
  obtain ⟨h1,l2⟩ := l1.store (j := 2) (word := c.caller) (ptr := c.frame) (a := c.frame) e
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl rfl) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have ptr2 : m2.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have field2 : c.field (c.request+176) := .inl rfl
  have ok2 : c.readable (c.request+176) 8 := ⟨rfl,.inr field2⟩
  have read2 : loadWord p m2 (c.request+176) = word c.q.connection := by
    have eq2 : m2.mem = (spills c p s).mem := rfl
    rw [sameRead p eq2,readField e field2]
    exact e.inputs.connection
  let m3 := advanceRegister c.base 2 m2 .x13 (word c.q.connection)
  obtain ⟨h2,l3⟩ := l2.load (j:=3) (ptr:=c.request) (a:=c.request+176) (word:=word c.q.connection) e
    (.Regidx 11) (.Regidx 13) 176 .x13 (fun x => x) rfl ok2 (alignRead e ok2) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr2))
    read2 put13 rfl (by decide) rfl
  have r2 : Recorded c (event c.base 2 (some (c.request+176,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x11).map (fun y => (y + (176#64),8))) = _
    rw [ptr2]; rfl
  have lhs3 : m3.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have rhs3 : m3.regs.get? .x13 = some (word c.q.connection) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have ex3 := Observed.RISCV64.execute_add (prepared c.base 3 m3) _ (.Regidx 13) (.Regidx 10) (.Regidx 13) _ _
    (reg10 _ _ ((prepare_read (by decide)).trans lhs3)) (reg13 _ _ ((prepare_read (by decide)).trans rhs3)) (put13 _ _)
  let m4 := advanceRegister c.base 3 m3 .x13 (c.owner)
  obtain ⟨h3,l4⟩ := l3.writeReg (j:=4) e .x13 (c.owner) rfl (by decide) rfl ex3
  have r3 : Recorded c (event c.base 3) m3 m4 := h3.recorded rfl
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 4 m4) _ (.Regidx 0) (.Regidx 14) 4095 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 4 m4) = .ok 0#64 _ from rfl) (put14 _ _)
  let m5 := advanceRegister c.base 4 m4 .x14 (-1#64)
  obtain ⟨h4,l5⟩ := l4.writeReg (j:=5) e .x14 (-1#64) rfl (by decide) rfl ex4
  have r4 : Recorded c (event c.base 4) m4 m5 := h4.recorded rfl
  have ptr5 : m5.regs.get? .x13 = some (c.owner) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have val5 : m5.regs.get? .x14 = some (-1#64) := by
    simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  let m6 := storeAdvanced p c.base 5 m5 c.current (-1)
  have ok5 : c.writable c.current := .inr rfl
  obtain ⟨h5,l6⟩ := l5.store (j:=6) (word:= -1) (ptr:=c.owner) (a:=c.current) e
    (.Regidx 14) (.Regidx 13) 1464 rfl ok5 (alignWrite e ok5) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr5))
    (reg14 _ _ ((prepare_read (by decide)).trans val5)) rfl
  have r5 : Recorded c (event c.base 5 (some (c.current,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x13).map (fun y => (y + (1464#64),8))) = _
    rw [ptr5]; rfl
  have ptr6 : m6.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have field6 : c.field (c.request+184) := .inr (.inl rfl)
  have ok6 : c.readable (c.request+184) 8 := ⟨rfl,.inr field6⟩
  have read6 : loadWord p m6 (c.request+184) = c.q.live := by
    have eq6 : m6.mem = (pending c p s).mem := rfl
    rw [sameRead p eq6,readPending e field6]
    exact e.inputs.used
  let m7 := advanceRegister c.base 6 m6 .x14 (c.q.live)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.request) (a:=c.request+184) (word:=c.q.live) e
    (.Regidx 11) (.Regidx 14) 184 .x14 (fun x => x) rfl ok6 (alignRead e ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans ptr6))
    read6 put14 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.request+184,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map (fun y => (y + (184#64),8))) = _
    rw [ptr6]; rfl
  have left7 : m7.regs.get? .x14 = some (c.q.live) := by
    simp (disch := decide) only [m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  let m8 := proceed c.base 7 m7
  have ex7 := branch7 e l7 left7
  dsimp only at ex7
  erw [if_neg live] at ex7
  obtain ⟨h7,l8⟩ := l7.fall (j:=8) e rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have ptr8 : m8.regs.get? .x13 = some (c.owner) := by
    simp (disch := decide) only [m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have field8 : c.field (c.owner+1480) := .inr (.inr (.inl ⟨live,rfl⟩))
  have ok8 : c.readable (c.owner+1480) 8 := ⟨rfl,.inr field8⟩
  have read8 : loadWord p m8 (c.owner+1480) = c.q.flags := by
    have eq8 : m8.mem = (pending c p s).mem := rfl
    rw [sameRead p eq8,readPending e field8]
    exact e.inputs.flags live
  let m9 := advanceRegister c.base 8 m8 .x14 (c.q.flags)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.owner) (a:=c.owner+1480) (word:=c.q.flags) e
    (.Regidx 13) (.Regidx 14) 1480 .x14 (fun x => x) rfl ok8 (alignRead e ok8) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans ptr8))
    read8 put14 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.owner+1480,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x13).map (fun y => (y + (1480#64),8))) = _
    rw [ptr8]; rfl
  have lhs9 : m9.regs.get? .x14 = some (c.q.flags) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have ex9 := ShellSize.RISCV64.execute_andi (prepared c.base 9 m9) _ (.Regidx 14) (.Regidx 15) 8 _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs9)) (put15 _ _)
  let m10 := advanceRegister c.base 9 m9 .x15 (c.q.flags &&& 8#64)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x15 (c.q.flags &&& 8#64) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have left10 : m10.regs.get? .x15 = some (c.q.flags &&& 8#64) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  let m11 := proceed c.base 10 m10
  have ex10 := branch10 e l10 left10
  dsimp only at ex10
  erw [if_neg (fun ne => ne rst)] at ex10
  obtain ⟨h10,l11⟩ := l10.fall (j:=11) e rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have lhs11 : m11.regs.get? .x14 = some (c.q.flags) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have ex11 := ShellSize.RISCV64.execute_andi (prepared c.base 11 m11) _ (.Regidx 14) (.Regidx 15) 4 _
    (reg14 _ _ ((prepare_read (by decide)).trans lhs11)) (put15 _ _)
  let m12 := advanceRegister c.base 11 m11 .x15 (c.q.flags &&& 4#64)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x15 (c.q.flags &&& 4#64) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have left12 : m12.regs.get? .x15 = some (c.q.flags &&& 4#64) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  let m13 := redirect c.base 12 21 m12
  have ex12 := branch12 e l12 left12
  dsimp only at ex12
  erw [if_pos fin] at ex12
  obtain ⟨h12,l13⟩ := l12.taken (j:=21) e ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have sp : m13.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,e.statePtr,e.requestPtr,e.actionPtr]
  have done : Miss c p s m13 := ⟨l13,sp,rfl⟩
  rw [path]
  exact ⟨_,r0 (r1 (r2 (r3 (r4 (r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (.done _))))))))))))),done⟩

end Libp2p.MuxEndFrame.RISCV64
