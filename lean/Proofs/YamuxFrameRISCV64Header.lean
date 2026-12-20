import Models.YamuxFrameRISCV64Events
import Proofs.YamuxFrameRISCV64Scratch
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem versionByte (e : Boundary c p s)
    (h : At c p s t (c.base+24))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (val4 : (view p t).read64 (c.a.input) = word (offset c.a.q))
    (fit1432 : ∀ y, covers (c.a.connection+1432) 8 y → covers c.a.state c.a.extent y)
    (val7 : (view p t).read64 (c.a.connection+1432) = c.a.q.first) :
    ∃ u, Segment c.base c.caller t (versionByteEvents c) u ∧ At c p s u (c.base+48) ∧
      (view p u) = ((view p t).write64 (c.frame+48) (word (offset c.a.q))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some ((c.a.q.first &&& 255)) ∧
      u.regs.get? .x17 = some (c.a.q.first) := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m6 := t
  have l6 : Live c p s m6 6 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p6_11 : m6.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ok6 : c.access (c.a.input) 8 := ⟨rfl,(.inr .selected)⟩
  have value6 : loadWord p m6 (c.a.input) = word (offset c.a.q) := by
    rw [readView]
    simp only [m6,kept_view,store_view e]
    exact val4
  let m7 := advanceRegister c.base 6 m6 .x14 (word (offset c.a.q))
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.a.input) (a:=c.a.input) (word:=word (offset c.a.q)) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok6 (e.readAligned _ _ ok6) (by change c.a.input + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p6_11)) value6 put14 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.a.input,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p6_11]; simp
  have p7_2 : m7.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have p7_14 : m7.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ok7 : c.writable (c.frame+48) := (.inl ⟨48,by decide,by decide,by decide,rfl⟩)
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+48) (word (offset c.a.q))
  obtain ⟨h7,l8⟩ := l7.store (j:=8) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 14) (.Regidx 2) 48 rfl ok7 (e.writeAligned _ ok7) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p7_2)) (reg14 _ _ ((prepare_read (by decide)).trans p7_14)) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+48,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p7_2]; rfl
  have p8_14 : m8.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have p8_10 : m8.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex8 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 8 m8) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (offset c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p8_14)) (reg10 _ _ ((prepare_read (by decide)).trans p8_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex8
  let m9 := advanceRegister c.base 8 m8 .x14 (c.a.connection)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x14 (c.a.connection) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have p9_14 : m9.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ok9 : c.access (c.a.connection+1432) 8 := ⟨rfl,(.inr (.stateWord fit1432))⟩
  have value9 : loadWord p m9 (c.a.connection+1432) = c.a.q.first := by
    rw [readView]
    simp only [m9,m8,m7,m6,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.connection+1432) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1432) hy)))]
    exact val7
  let m10 := advanceRegister c.base 9 m9 .x17 (c.a.q.first)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.a.connection) (a:=c.a.connection+1432) (word:=c.a.q.first) e
    (.Regidx 14) (.Regidx 17) 1432 .x17 id rfl ok9 (e.readAligned _ _ ok9) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p9_14)) value9 put17 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.a.connection+1432,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x14).map fun a => (a+1432#64,8)) = _
    rw [p9_14]; rfl
  have p10_17 : m10.regs.get? .x17 = some (c.a.q.first) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex10 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 10 m10) _ (.Regidx 17) (.Regidx 15) .ADDI (c.a.q.first) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p10_17)) (put15 _ _)
  have same10 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.first) 0 = c.a.q.first := by
    change c.a.q.first + 0#64 = _
    simp
  rw [same10] at ex10
  let m11 := advanceRegister c.base 10 m10 .x15 (c.a.q.first)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x15 (c.a.q.first) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have p11_15 : m11.regs.get? .x15 = some (c.a.q.first) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex11 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 11 m11) _ (.Regidx 15) (.Regidx 15) .ANDI (c.a.q.first) 255
    (reg15 _ _ ((prepare_read (by decide)).trans p11_15)) (put15 _ _)
  let m12 := advanceRegister c.base 11 m11 .x15 ((c.a.q.first &&& 255))
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x15 ((c.a.q.first &&& 255)) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have fr7 : Same c p s m7 := Same.advance h.frame c.base 6 .x14 (word (offset c.a.q))
  have fr8 : Same c p s m8 := store_frame e fr7 ok7
  have fr9 : Same c p s m9 := Same.advance fr8 c.base 8 .x14 (c.a.connection)
  have fr10 : Same c p s m10 := Same.advance fr9 c.base 9 .x17 (c.a.q.first)
  have fr11 : Same c p s m11 := Same.advance fr10 c.base 10 .x15 (c.a.q.first)
  have fr12 : Same c p s m12 := Same.advance fr11 c.base 11 .x15 ((c.a.q.first &&& 255))
  have mem : view p m12 = ((view p t).write64 (c.frame+48) (word (offset c.a.q))) := by
    simp only [m12,m11,m10,m9,m8,m7,m6,kept_view,store_view e]
  have saved : Slots c s (view p m12) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 48 (by decide) (by decide) (by decide) (word (offset c.a.q)))
  refine ⟨m12,(r6 (r7 (r8 (r9 (r10 (r11 (.done _))))))),⟨⟨l12.stable,fr12,saved⟩,l12.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]


theorem typeFlags (e : Boundary c p s)
    (h : At c p s t (c.base+52))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in7 : t.regs.get? .x17 = some (c.a.q.first)) :
    ∃ u, Segment c.base c.caller t (typeFlagsEvents c) u ∧ At c p s u (c.base+104) ∧
      (view p u) = (((view p t).write64 (c.frame+104) (((c.a.q.first >>> 8) &&& 255))).write64 (c.frame+112) (((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255)))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x17 = some (c.a.q.first) := by
  let m13 := t
  have l13 : Live c p s m13 13 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p13_17 : m13.regs.get? .x17 = some (c.a.q.first) := by
    simp (disch := decide) only [m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex13 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 13 m13) _ (.Regidx 17) (.Regidx 15) .ADDI (c.a.q.first) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p13_17)) (put15 _ _)
  have same13 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.first) 0 = c.a.q.first := by
    change c.a.q.first + 0#64 = _
    simp
  rw [same13] at ex13
  let m14 := advanceRegister c.base 13 m13 .x15 (c.a.q.first)
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x15 (c.a.q.first) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have p14_15 : m14.regs.get? .x15 = some (c.a.q.first) := by
    simp (disch := decide) only [m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex14 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 14 m14) _ (.Regidx 15) (.Regidx 15) .SRLI (c.a.q.first) 8
    (reg15 _ _ ((prepare_read (by decide)).trans p14_15)) (put15 _ _)
  let m15 := advanceRegister c.base 14 m14 .x15 ((c.a.q.first >>> 8))
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x15 ((c.a.q.first >>> 8)) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have p15_15 : m15.regs.get? .x15 = some ((c.a.q.first >>> 8)) := by
    simp (disch := decide) only [m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex15 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 15 m15) _ (.Regidx 15) (.Regidx 15) .ANDI ((c.a.q.first >>> 8)) 255
    (reg15 _ _ ((prepare_read (by decide)).trans p15_15)) (put15 _ _)
  let m16 := advanceRegister c.base 15 m15 .x15 (((c.a.q.first >>> 8) &&& 255))
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x15 (((c.a.q.first >>> 8) &&& 255)) rfl (by decide) rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have p16_2 : m16.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have p16_15 : m16.regs.get? .x15 = some (((c.a.q.first >>> 8) &&& 255)) := by
    simp (disch := decide) only [m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ok16 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,by decide,rfl⟩)
  let m17 := storeAdvanced p c.base 16 m16 (c.frame+104) (((c.a.q.first >>> 8) &&& 255))
  obtain ⟨h16,l17⟩ := l16.store (j:=17) (ptr:=c.frame) (a:=c.frame+104) (word:=((c.a.q.first >>> 8) &&& 255)) e
    (.Regidx 15) (.Regidx 2) 104 rfl ok16 (e.writeAligned _ ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p16_2)) (reg15 _ _ ((prepare_read (by decide)).trans p16_15)) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+104,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p16_2]; rfl
  have p17_17 : m17.regs.get? .x17 = some (c.a.q.first) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex17 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 17 m17) _ (.Regidx 17) (.Regidx 15) .ADDI (c.a.q.first) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p17_17)) (put15 _ _)
  have same17 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.first) 0 = c.a.q.first := by
    change c.a.q.first + 0#64 = _
    simp
  rw [same17] at ex17
  let m18 := advanceRegister c.base 17 m17 .x15 (c.a.q.first)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x15 (c.a.q.first) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have p18_15 : m18.regs.get? .x15 = some (c.a.q.first) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex18 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 18 m18) _ (.Regidx 15) (.Regidx 15) .SRLI (c.a.q.first) 16
    (reg15 _ _ ((prepare_read (by decide)).trans p18_15)) (put15 _ _)
  let m19 := advanceRegister c.base 18 m18 .x15 ((c.a.q.first >>> 16))
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x15 ((c.a.q.first >>> 16)) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have p19_15 : m19.regs.get? .x15 = some ((c.a.q.first >>> 16)) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex19 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 19 m19) _ (.Regidx 15) (.Regidx 15) .ANDI ((c.a.q.first >>> 16)) 255
    (reg15 _ _ ((prepare_read (by decide)).trans p19_15)) (put15 _ _)
  let m20 := advanceRegister c.base 19 m19 .x15 (((c.a.q.first >>> 16) &&& 255))
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x15 (((c.a.q.first >>> 16) &&& 255)) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have p20_15 : m20.regs.get? .x15 = some (((c.a.q.first >>> 16) &&& 255)) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex20 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 20 m20) _ (.Regidx 15) (.Regidx 15) .SLLI (((c.a.q.first >>> 16) &&& 255)) 8
    (reg15 _ _ ((prepare_read (by decide)).trans p20_15)) (put15 _ _)
  let m21 := advanceRegister c.base 20 m20 .x15 ((((c.a.q.first >>> 16) &&& 255) <<< 8))
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x15 ((((c.a.q.first >>> 16) &&& 255) <<< 8)) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have p21_17 : m21.regs.get? .x17 = some (c.a.q.first) := by
    simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex21 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 21 m21) _ (.Regidx 17) (.Regidx 16) .ADDI (c.a.q.first) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p21_17)) (put16 _ _)
  have same21 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.first) 0 = c.a.q.first := by
    change c.a.q.first + 0#64 = _
    simp
  rw [same21] at ex21
  let m22 := advanceRegister c.base 21 m21 .x16 (c.a.q.first)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x16 (c.a.q.first) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have p22_16 : m22.regs.get? .x16 = some (c.a.q.first) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex22 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 22 m22) _ (.Regidx 16) (.Regidx 16) .SRLI (c.a.q.first) 24
    (reg16 _ _ ((prepare_read (by decide)).trans p22_16)) (put16 _ _)
  let m23 := advanceRegister c.base 22 m22 .x16 ((c.a.q.first >>> 24))
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x16 ((c.a.q.first >>> 24)) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have p23_16 : m23.regs.get? .x16 = some ((c.a.q.first >>> 24)) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex23 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 23 m23) _ (.Regidx 16) (.Regidx 16) .ANDI ((c.a.q.first >>> 24)) 255
    (reg16 _ _ ((prepare_read (by decide)).trans p23_16)) (put16 _ _)
  let m24 := advanceRegister c.base 23 m23 .x16 (((c.a.q.first >>> 24) &&& 255))
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x16 (((c.a.q.first >>> 24) &&& 255)) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have p24_15 : m24.regs.get? .x15 = some ((((c.a.q.first >>> 16) &&& 255) <<< 8)) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have p24_16 : m24.regs.get? .x16 = some (((c.a.q.first >>> 24) &&& 255)) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex24 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 24 m24) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .OR ((((c.a.q.first >>> 16) &&& 255) <<< 8)) (((c.a.q.first >>> 24) &&& 255))
    (reg15 _ _ ((prepare_read (by decide)).trans p24_15)) (reg16 _ _ ((prepare_read (by decide)).trans p24_16)) (put15 _ _)
  let m25 := advanceRegister c.base 24 m24 .x15 (((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255)))
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x15 (((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255))) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have p25_2 : m25.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have p25_15 : m25.regs.get? .x15 = some (((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255))) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ok25 : c.writable (c.frame+112) := (.inl ⟨112,by decide,by decide,by decide,rfl⟩)
  let m26 := storeAdvanced p c.base 25 m25 (c.frame+112) (((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255)))
  obtain ⟨h25,l26⟩ := l25.store (j:=26) (ptr:=c.frame) (a:=c.frame+112) (word:=((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255))) e
    (.Regidx 15) (.Regidx 2) 112 rfl ok25 (e.writeAligned _ ok25) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p25_2)) (reg15 _ _ ((prepare_read (by decide)).trans p25_15)) rfl
  have r25 : Recorded c (event c.base 25 (some (c.frame+112,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p25_2]; rfl
  have fr14 : Same c p s m14 := Same.advance h.frame c.base 13 .x15 (c.a.q.first)
  have fr15 : Same c p s m15 := Same.advance fr14 c.base 14 .x15 ((c.a.q.first >>> 8))
  have fr16 : Same c p s m16 := Same.advance fr15 c.base 15 .x15 (((c.a.q.first >>> 8) &&& 255))
  have fr17 : Same c p s m17 := store_frame e fr16 ok16
  have fr18 : Same c p s m18 := Same.advance fr17 c.base 17 .x15 (c.a.q.first)
  have fr19 : Same c p s m19 := Same.advance fr18 c.base 18 .x15 ((c.a.q.first >>> 16))
  have fr20 : Same c p s m20 := Same.advance fr19 c.base 19 .x15 (((c.a.q.first >>> 16) &&& 255))
  have fr21 : Same c p s m21 := Same.advance fr20 c.base 20 .x15 ((((c.a.q.first >>> 16) &&& 255) <<< 8))
  have fr22 : Same c p s m22 := Same.advance fr21 c.base 21 .x16 (c.a.q.first)
  have fr23 : Same c p s m23 := Same.advance fr22 c.base 22 .x16 ((c.a.q.first >>> 24))
  have fr24 : Same c p s m24 := Same.advance fr23 c.base 23 .x16 (((c.a.q.first >>> 24) &&& 255))
  have fr25 : Same c p s m25 := Same.advance fr24 c.base 24 .x15 (((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255)))
  have fr26 : Same c p s m26 := store_frame e fr25 ok25
  have mem : view p m26 = (((view p t).write64 (c.frame+104) (((c.a.q.first >>> 8) &&& 255))).write64 (c.frame+112) (((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255)))) := by
    simp only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,kept_view,store_view e]
  have saved : Slots c s (view p m26) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) (((c.a.q.first >>> 8) &&& 255))) 112 (by decide) (by decide) (by decide) (((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255))))
  refine ⟨m26,(r13 (r14 (r15 (r16 (r17 (r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (.done _)))))))))))))),⟨⟨l26.stable,fr26,saved⟩,l26.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]


theorem streamID (e : Boundary c p s)
    (h : At c p s t (c.base+104))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in7 : t.regs.get? .x17 = some (c.a.q.first)) :
    ∃ u, Segment c.base c.caller t (streamIDEvents c) u ∧ At c p s u (c.base+176) ∧
      (view p u) = ((view p t).write64 (c.frame+72) (((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56)))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  let m26 := t
  have l26 : Live c p s m26 26 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p26_17 : m26.regs.get? .x17 = some (c.a.q.first) := by
    simp (disch := decide) only [m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex26 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 26 m26) _ (.Regidx 17) (.Regidx 15) .ADDI (c.a.q.first) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p26_17)) (put15 _ _)
  have same26 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.first) 0 = c.a.q.first := by
    change c.a.q.first + 0#64 = _
    simp
  rw [same26] at ex26
  let m27 := advanceRegister c.base 26 m26 .x15 (c.a.q.first)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x15 (c.a.q.first) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have p27_15 : m27.regs.get? .x15 = some (c.a.q.first) := by
    simp (disch := decide) only [m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex27 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 27 m27) _ (.Regidx 15) (.Regidx 15) .SRLI (c.a.q.first) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p27_15)) (put15 _ _)
  let m28 := advanceRegister c.base 27 m27 .x15 ((c.a.q.first >>> 32))
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x15 ((c.a.q.first >>> 32)) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have p28_15 : m28.regs.get? .x15 = some ((c.a.q.first >>> 32)) := by
    simp (disch := decide) only [m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex28 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 28 m28) _ (.Regidx 15) (.Regidx 15) .ANDI ((c.a.q.first >>> 32)) 255
    (reg15 _ _ ((prepare_read (by decide)).trans p28_15)) (put15 _ _)
  let m29 := advanceRegister c.base 28 m28 .x15 (((c.a.q.first >>> 32) &&& 255))
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x15 (((c.a.q.first >>> 32) &&& 255)) rfl (by decide) rfl ex28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have p29_15 : m29.regs.get? .x15 = some (((c.a.q.first >>> 32) &&& 255)) := by
    simp (disch := decide) only [m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex29 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 29 m29) _ (.Regidx 15) (.Regidx 15) .SLLI (((c.a.q.first >>> 32) &&& 255)) 8
    (reg15 _ _ ((prepare_read (by decide)).trans p29_15)) (put15 _ _)
  let m30 := advanceRegister c.base 29 m29 .x15 ((((c.a.q.first >>> 32) &&& 255) <<< 8))
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x15 ((((c.a.q.first >>> 32) &&& 255) <<< 8)) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have p30_17 : m30.regs.get? .x17 = some (c.a.q.first) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex30 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 30 m30) _ (.Regidx 17) (.Regidx 16) .ADDI (c.a.q.first) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p30_17)) (put16 _ _)
  have same30 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.first) 0 = c.a.q.first := by
    change c.a.q.first + 0#64 = _
    simp
  rw [same30] at ex30
  let m31 := advanceRegister c.base 30 m30 .x16 (c.a.q.first)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x16 (c.a.q.first) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have p31_16 : m31.regs.get? .x16 = some (c.a.q.first) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex31 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 31 m31) _ (.Regidx 16) (.Regidx 16) .SRLI (c.a.q.first) 40
    (reg16 _ _ ((prepare_read (by decide)).trans p31_16)) (put16 _ _)
  let m32 := advanceRegister c.base 31 m31 .x16 ((c.a.q.first >>> 40))
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x16 ((c.a.q.first >>> 40)) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have p32_16 : m32.regs.get? .x16 = some ((c.a.q.first >>> 40)) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex32 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 32 m32) _ (.Regidx 16) (.Regidx 16) .ANDI ((c.a.q.first >>> 40)) 255
    (reg16 _ _ ((prepare_read (by decide)).trans p32_16)) (put16 _ _)
  let m33 := advanceRegister c.base 32 m32 .x16 (((c.a.q.first >>> 40) &&& 255))
  obtain ⟨h32,l33⟩ := l32.writeReg (j:=33) e .x16 (((c.a.q.first >>> 40) &&& 255)) rfl (by decide) rfl ex32
  have r32 : Recorded c (event c.base 32) m32 m33 := h32.recorded rfl
  have p33_15 : m33.regs.get? .x15 = some ((((c.a.q.first >>> 32) &&& 255) <<< 8)) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have p33_16 : m33.regs.get? .x16 = some (((c.a.q.first >>> 40) &&& 255)) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex33 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 33 m33) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .OR ((((c.a.q.first >>> 32) &&& 255) <<< 8)) (((c.a.q.first >>> 40) &&& 255))
    (reg15 _ _ ((prepare_read (by decide)).trans p33_15)) (reg16 _ _ ((prepare_read (by decide)).trans p33_16)) (put15 _ _)
  let m34 := advanceRegister c.base 33 m33 .x15 (((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)))
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x15 (((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255))) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have p34_15 : m34.regs.get? .x15 = some (((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255))) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex34 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 34 m34) _ (.Regidx 15) (.Regidx 15) .SLLI (((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255))) 8
    (reg15 _ _ ((prepare_read (by decide)).trans p34_15)) (put15 _ _)
  let m35 := advanceRegister c.base 34 m34 .x15 ((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8))
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x15 ((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8)) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have p35_17 : m35.regs.get? .x17 = some (c.a.q.first) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex35 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 35 m35) _ (.Regidx 17) (.Regidx 16) .ADDI (c.a.q.first) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p35_17)) (put16 _ _)
  have same35 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.first) 0 = c.a.q.first := by
    change c.a.q.first + 0#64 = _
    simp
  rw [same35] at ex35
  let m36 := advanceRegister c.base 35 m35 .x16 (c.a.q.first)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x16 (c.a.q.first) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have p36_16 : m36.regs.get? .x16 = some (c.a.q.first) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex36 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 36 m36) _ (.Regidx 16) (.Regidx 16) .SRLI (c.a.q.first) 48
    (reg16 _ _ ((prepare_read (by decide)).trans p36_16)) (put16 _ _)
  let m37 := advanceRegister c.base 36 m36 .x16 ((c.a.q.first >>> 48))
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x16 ((c.a.q.first >>> 48)) rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have p37_16 : m37.regs.get? .x16 = some ((c.a.q.first >>> 48)) := by
    simp (disch := decide) only [m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex37 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 37 m37) _ (.Regidx 16) (.Regidx 16) .ANDI ((c.a.q.first >>> 48)) 255
    (reg16 _ _ ((prepare_read (by decide)).trans p37_16)) (put16 _ _)
  let m38 := advanceRegister c.base 37 m37 .x16 (((c.a.q.first >>> 48) &&& 255))
  obtain ⟨h37,l38⟩ := l37.writeReg (j:=38) e .x16 (((c.a.q.first >>> 48) &&& 255)) rfl (by decide) rfl ex37
  have r37 : Recorded c (event c.base 37) m37 m38 := h37.recorded rfl
  have p38_15 : m38.regs.get? .x15 = some ((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8)) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have p38_16 : m38.regs.get? .x16 = some (((c.a.q.first >>> 48) &&& 255)) := by
    simp (disch := decide) only [m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex38 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 38 m38) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .OR ((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8)) (((c.a.q.first >>> 48) &&& 255))
    (reg15 _ _ ((prepare_read (by decide)).trans p38_15)) (reg16 _ _ ((prepare_read (by decide)).trans p38_16)) (put15 _ _)
  let m39 := advanceRegister c.base 38 m38 .x15 (((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)))
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x15 (((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255))) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have p39_15 : m39.regs.get? .x15 = some (((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255))) := by
    simp (disch := decide) only [m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex39 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 39 m39) _ (.Regidx 15) (.Regidx 15) .SLLI (((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255))) 8
    (reg15 _ _ ((prepare_read (by decide)).trans p39_15)) (put15 _ _)
  let m40 := advanceRegister c.base 39 m39 .x15 ((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8))
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x15 ((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8)) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have p40_17 : m40.regs.get? .x17 = some (c.a.q.first) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex40 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 40 m40) _ (.Regidx 17) (.Regidx 16) .ADDI (c.a.q.first) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p40_17)) (put16 _ _)
  have same40 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.first) 0 = c.a.q.first := by
    change c.a.q.first + 0#64 = _
    simp
  rw [same40] at ex40
  let m41 := advanceRegister c.base 40 m40 .x16 (c.a.q.first)
  obtain ⟨h40,l41⟩ := l40.writeReg (j:=41) e .x16 (c.a.q.first) rfl (by decide) rfl ex40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  have p41_16 : m41.regs.get? .x16 = some (c.a.q.first) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex41 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 41 m41) _ (.Regidx 16) (.Regidx 16) .SRLI (c.a.q.first) 56
    (reg16 _ _ ((prepare_read (by decide)).trans p41_16)) (put16 _ _)
  let m42 := advanceRegister c.base 41 m41 .x16 ((c.a.q.first >>> 56))
  obtain ⟨h41,l42⟩ := l41.writeReg (j:=42) e .x16 ((c.a.q.first >>> 56)) rfl (by decide) rfl ex41
  have r41 : Recorded c (event c.base 41) m41 m42 := h41.recorded rfl
  have p42_15 : m42.regs.get? .x15 = some ((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8)) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have p42_16 : m42.regs.get? .x16 = some ((c.a.q.first >>> 56)) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ex42 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 42 m42) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .OR ((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8)) ((c.a.q.first >>> 56))
    (reg15 _ _ ((prepare_read (by decide)).trans p42_15)) (reg16 _ _ ((prepare_read (by decide)).trans p42_16)) (put15 _ _)
  let m43 := advanceRegister c.base 42 m42 .x15 (((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56)))
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x15 (((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56))) rfl (by decide) rfl ex42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  have p43_2 : m43.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have p43_15 : m43.regs.get? .x15 = some (((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56))) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]
  have ok43 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m44 := storeAdvanced p c.base 43 m43 (c.frame+72) (((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56)))
  obtain ⟨h43,l44⟩ := l43.store (j:=44) (ptr:=c.frame) (a:=c.frame+72) (word:=((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56))) e
    (.Regidx 15) (.Regidx 2) 72 rfl ok43 (e.writeAligned _ ok43) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p43_2)) (reg15 _ _ ((prepare_read (by decide)).trans p43_15)) rfl
  have r43 : Recorded c (event c.base 43 (some (c.frame+72,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p43_2]; rfl
  have fr27 : Same c p s m27 := Same.advance h.frame c.base 26 .x15 (c.a.q.first)
  have fr28 : Same c p s m28 := Same.advance fr27 c.base 27 .x15 ((c.a.q.first >>> 32))
  have fr29 : Same c p s m29 := Same.advance fr28 c.base 28 .x15 (((c.a.q.first >>> 32) &&& 255))
  have fr30 : Same c p s m30 := Same.advance fr29 c.base 29 .x15 ((((c.a.q.first >>> 32) &&& 255) <<< 8))
  have fr31 : Same c p s m31 := Same.advance fr30 c.base 30 .x16 (c.a.q.first)
  have fr32 : Same c p s m32 := Same.advance fr31 c.base 31 .x16 ((c.a.q.first >>> 40))
  have fr33 : Same c p s m33 := Same.advance fr32 c.base 32 .x16 (((c.a.q.first >>> 40) &&& 255))
  have fr34 : Same c p s m34 := Same.advance fr33 c.base 33 .x15 (((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)))
  have fr35 : Same c p s m35 := Same.advance fr34 c.base 34 .x15 ((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8))
  have fr36 : Same c p s m36 := Same.advance fr35 c.base 35 .x16 (c.a.q.first)
  have fr37 : Same c p s m37 := Same.advance fr36 c.base 36 .x16 ((c.a.q.first >>> 48))
  have fr38 : Same c p s m38 := Same.advance fr37 c.base 37 .x16 (((c.a.q.first >>> 48) &&& 255))
  have fr39 : Same c p s m39 := Same.advance fr38 c.base 38 .x15 (((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)))
  have fr40 : Same c p s m40 := Same.advance fr39 c.base 39 .x15 ((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8))
  have fr41 : Same c p s m41 := Same.advance fr40 c.base 40 .x16 (c.a.q.first)
  have fr42 : Same c p s m42 := Same.advance fr41 c.base 41 .x16 ((c.a.q.first >>> 56))
  have fr43 : Same c p s m43 := Same.advance fr42 c.base 42 .x15 (((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56)))
  have fr44 : Same c p s m44 := store_frame e fr43 ok43
  have mem : view p m44 = ((view p t).write64 (c.frame+72) (((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56)))) := by
    simp only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,kept_view,store_view e]
  have saved : Slots c s (view p m44) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56))))
  refine ⟨m44,(r26 (r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (r36 (r37 (r38 (r39 (r40 (r41 (r42 (r43 (.done _))))))))))))))))))),⟨⟨l44.stable,fr44,saved⟩,l44.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in7]


end Libp2p.YamuxFrame.RISCV64
