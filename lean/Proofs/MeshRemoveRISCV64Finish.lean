import Proofs.MeshRemoveRISCV64Ready
noncomputable section
namespace Libp2p.MeshRemove.RISCV64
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



theorem exitBody (e : Boundary c p s) (ready : Ready c p s t) :
    ∃ u, Segment c.base c.caller t (tailTrace c) u ∧ ABI c p s u ∧ Value c p s u := by
  obtain ⟨l5,sp,zero,ctl,cell,topic,member,count,link,delta⟩ := ready
  let m5 := t
  have p5_2 : m5.regs.get? .x2 = some c.frame := sp
  have ok5 : c.writable (c.frame) := .inl (.inl rfl)
  have value5 : loadWord p m5 (c.frame) = c.cell := by
    rw [sameRead p (show m5.mem = (t).mem from rfl)]
    exact cell
  let m6 := advanceRegister c.base 5 m5 .x12 (c.cell)
  obtain ⟨h5,l6⟩ := l5.load (j:=6) (ptr:=c.frame) (a:=c.frame) (word:=c.cell) e
    (.Regidx 2) (.Regidx 12) 0 .x12 id rfl (canRead ok5) (alignWrite e ok5) (by change c.frame + 0#64 = _; simp)
    (read_x2 _ _ ((prepare_read (by decide)).trans p5_2)) value5 put12 rfl (by decide) rfl
  have r5 : Recorded c (event c.base 5 (some (c.frame,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x2).map fun a => (a+0#64,8)) = _
    rw [p5_2]; simp
  have p6_2 : m6.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m6,m5,advance_known,advance_other,store_other,sp]
  have ok6 : c.writable (c.frame+8) := .inl (.inr (.inl rfl))
  have value6 : loadWord p m6 (c.frame+8) = c.topic := by
    rw [sameRead p (show m6.mem = (t).mem from rfl)]
    exact topic
  let m7 := advanceRegister c.base 6 m6 .x13 (c.topic)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.frame) (a:=c.frame+8) (word:=c.topic) e
    (.Regidx 2) (.Regidx 13) 8 .x13 id rfl (canRead ok6) (alignWrite e ok6) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p6_2)) value6 put13 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.frame+8,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p6_2]; rfl
  have p7_12 : m7.regs.get? .x12 = some (c.cell) := by
    simp (disch := decide) only [m7,m6,m5,advance_known,advance_other,store_other,sp]
  have ok7 : c.writable (c.cell) := .inr (.inl rfl)
  have value7 : loadWord p m7 (c.cell) = c.q.departure.member := by
    rw [sameRead p (show m7.mem = (t).mem from rfl)]
    exact member
  let m8 := advanceRegister c.base 7 m7 .x5 (c.q.departure.member)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.cell) (a:=c.cell) (word:=c.q.departure.member) e
    (.Regidx 12) (.Regidx 5) 0 .x5 id rfl (canRead ok7) (alignWrite e ok7) (by change c.cell + 0#64 = _; simp)
    (reg12 _ _ ((prepare_read (by decide)).trans p7_12)) value7 put5 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.cell,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x12).map fun a => (a+0#64,8)) = _
    rw [p7_12]; simp
  have p8_5 : m8.regs.get? .x5 = some (c.q.departure.member) := by
    simp (disch := decide) only [m8,m7,m6,m5,advance_known,advance_other,store_other,sp]
  have ex8 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 8 m8) _ (.Regidx 5) (.Regidx 5) .ANDI c.q.departure.member 4093
    (reg5 _ _ ((prepare_read (by decide)).trans p8_5)) (put5 _ _)
  let m9 := advanceRegister c.base 8 m8 .x5 (remaining c.q)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x5 (remaining c.q) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have p9_12 : m9.regs.get? .x12 = some (c.cell) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,advance_known,advance_other,store_other,sp]
  have ok9 : c.writable (c.cell) := .inr (.inl rfl)
  have p9_5 : m9.regs.get? .x5 = some (remaining c.q) := by
    simp (disch := decide) only [m9,m8,m7,m6,m5,advance_known,advance_other,store_other,sp]
  let m10 := storeAdvanced p c.base 9 m9 (c.cell) (remaining c.q)
  obtain ⟨h9,l10⟩ := l9.store (j:=10) (ptr:=c.cell) (a:=c.cell) (word:=remaining c.q) e
    (.Regidx 5) (.Regidx 12) 0 rfl ok9 (alignWrite e ok9) (by change c.cell + 0#64 = _; simp)
    (reg12 _ _ ((prepare_read (by decide)).trans p9_12)) (reg5 _ _ ((prepare_read (by decide)).trans p9_5)) rfl
  have r9 : Recorded c (event c.base 9 (some (c.cell,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x12).map fun a => (a+0#64,8)) = _
    rw [p9_12]; simp
  have p10_13 : m10.regs.get? .x13 = some (c.topic) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,m5,advance_known,advance_other,store_other,sp]
  have ok10 : c.writable (c.topic+288) := .inr (.inr (.inl rfl))
  have value10 : loadWord p m10 (c.topic+288) = c.q.mesh := by
    rw [sameRead p (show m10.mem = (clear c p t).mem from rfl)]
    exact count
  let m11 := advanceRegister c.base 10 m10 .x5 (c.q.mesh)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.topic) (a:=c.topic+288) (word:=c.q.mesh) e
    (.Regidx 13) (.Regidx 5) 288 .x5 id rfl (canRead ok10) (alignWrite e ok10) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p10_13)) value10 put5 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.topic+288,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x13).map fun a => (a+288#64,8)) = _
    rw [p10_13]; rfl
  have p11_5 : m11.regs.get? .x5 = some (c.q.mesh) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,m5,advance_known,advance_other,store_other,sp]
  have ex11 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 11 m11) _ (.Regidx 5) (.Regidx 5) .ADDI c.q.mesh 4095
    (reg5 _ _ ((prepare_read (by decide)).trans p11_5)) (put5 _ _)
  have dec : BehaviourPenalty.RISCV64.immediateResult .ADDI c.q.mesh 4095 = c.q.mesh-1 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [dec] at ex11
  let m12 := advanceRegister c.base 11 m11 .x5 (c.q.mesh-1)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x5 (c.q.mesh-1) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have p12_13 : m12.regs.get? .x13 = some (c.topic) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,advance_known,advance_other,store_other,sp]
  have ok12 : c.writable (c.topic+288) := .inr (.inr (.inl rfl))
  have p12_5 : m12.regs.get? .x5 = some (c.q.mesh-1) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,m5,advance_known,advance_other,store_other,sp]
  let m13 := storeAdvanced p c.base 12 m12 (c.topic+288) (c.q.mesh-1)
  obtain ⟨h12,l13⟩ := l12.store (j:=13) (ptr:=c.topic) (a:=c.topic+288) (word:=c.q.mesh-1) e
    (.Regidx 5) (.Regidx 13) 288 rfl ok12 (alignWrite e ok12) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p12_13)) (reg5 _ _ ((prepare_read (by decide)).trans p12_5)) rfl
  have r12 : Recorded c (event c.base 12 (some (c.topic+288,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x13).map fun a => (a+288#64,8)) = _
    rw [p12_13]; rfl
  have p13_2 : m13.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_known,advance_other,store_other,sp]
  have ok13 : c.writable (c.frame+24) := .inl (.inr (.inr rfl))
  have value13 : loadWord p m13 (c.frame+24) = c.caller := by
    rw [sameRead p (show m13.mem = (finish c p t).mem from rfl)]
    exact link
  let m14 := advanceRegister c.base 13 m13 .x1 (c.caller)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.frame) (a:=c.frame+24) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 24 .x1 id rfl (canRead ok13) (alignWrite e ok13) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p13_2)) value13 write_x1 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.frame+24,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p13_2]; rfl
  have p14_2 : m14.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_known,advance_other,store_other,sp]
  have p14_1 : m14.regs.get? .x1 = some (c.caller) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_known,advance_other,store_other,sp]
  have p14_10 : m14.regs.get? .x10 = some (0) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,advance_known,advance_other,store_other,zero]
  have stack : (prepared c.base 14 m14).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p14_2
  have ex := execute_stack_adjust (prepared c.base 14 m14) c.frame 32#12 stack
  have eq : c.frame + (32#12).signExtend 64 = c.stack := by
    change c.stack - 32 + 32 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 14 m14 .x2 c.stack
  obtain ⟨h,l'⟩ := l14.writeReg (j:=15) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 14) m14 w := h.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p14_1]
  have prep : Stable p s (prepared c.base 15 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 15 w) c.caller (sequentialTarget c.base 15)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 15) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl
  refine ⟨u,r5 (r6 (r7 (r8 (r9 (r10 (r11 (r12 (r13 (r (last (.done _))))))))))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,?_,?_⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p14_1]
  · exact delta.same rfl
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p14_10]
  · simp (disch := decide) only [controls,u,returns,read_put_other,prepare_read,w,advance_other,
      m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,store_other]
    exact ctl

end Libp2p.MeshRemove.RISCV64
