import Models.ConnCloseRISCV64Events
import Proofs.ConnCloseRISCV64Scratch
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem select (e : Boundary c p s)
    (h : At c p s t (c.base+24))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in2 : t.regs.get? .x12 = some (c.a.actions))
    (in3 : t.regs.get? .x13 = some (c.a.now))
    (val4 : (view p t).read64 (c.a.input+8) = word (offset c.a.q))
    (val6 : (view p t).read64 (c.a.connection) = x) :
    ∃ u, Segment c.base c.caller t (selectEvents c) u ∧ At c p s u (c.base+44) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x12 = some (c.a.actions) ∧
      u.regs.get? .x13 = some (c.a.now) ∧
      u.regs.get? .x15 = some (((x >>> 32) - 1)) := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m6 := t
  have l6 : Live c p s m6 6 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p6_11 : m6.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in2,in3]
  have ok6 : c.access (c.a.input+8) 8 := ⟨rfl,(.inr .selected)⟩
  have value6 : loadWord p m6 (c.a.input+8) = word (offset c.a.q) := by
    rw [readView]
    simp only [m6,kept_view,store_view e]
    exact val4
  let m7 := advanceRegister c.base 6 m6 .x14 (word (offset c.a.q))
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.a.input) (a:=c.a.input+8) (word:=word (offset c.a.q)) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok6 (e.readAligned _ _ ok6) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p6_11)) value6 put14 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.a.input+8,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p6_11]; rfl
  have p7_14 : m7.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in2,in3]
  have p7_10 : m7.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in2,in3]
  have ex7 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 7 m7) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (offset c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p7_14)) (reg10 _ _ ((prepare_read (by decide)).trans p7_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex7
  let m8 := advanceRegister c.base 7 m7 .x14 (c.a.connection)
  obtain ⟨h7,l8⟩ := l7.writeReg (j:=8) e .x14 (c.a.connection) rfl (by decide) rfl ex7
  have r7 : Recorded c (event c.base 7) m7 m8 := h7.recorded rfl
  have p8_14 : m8.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in2,in3]
  have ok8 : c.access (c.a.connection) 8 := ⟨rfl,(.inr .header)⟩
  have value8 : loadWord p m8 (c.a.connection) = x := by
    rw [readView]
    simp only [m8,m7,m6,kept_view,store_view e]
    exact val6
  let m9 := advanceRegister c.base 8 m8 .x15 (x)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.a.connection) (a:=c.a.connection) (word:=x) e
    (.Regidx 14) (.Regidx 15) 0 .x15 id rfl ok8 (e.readAligned _ _ ok8) (by change c.a.connection + 0#64 = _; simp)
    (reg14 _ _ ((prepare_read (by decide)).trans p8_14)) value8 put15 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.a.connection,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x14).map fun a => (a+0#64,8)) = _
    rw [p8_14]; simp
  have p9_15 : m9.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in2,in3]
  have ex9 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 9 m9) _ (.Regidx 15) (.Regidx 15) .SRLI (x) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p9_15)) (put15 _ _)
  let m10 := advanceRegister c.base 9 m9 .x15 ((x >>> 32))
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x15 ((x >>> 32)) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have p10_15 : m10.regs.get? .x15 = some ((x >>> 32)) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in2,in3]
  have ex10 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 10 m10) _ (.Regidx 15) (.Regidx 15) .ADDI ((x >>> 32)) 4095
    (reg15 _ _ ((prepare_read (by decide)).trans p10_15)) (put15 _ _)
  rw [show BehaviourPenalty.RISCV64.immediateResult .ADDI (x >>> 32) 4095 = (x >>> 32) - 1 by change (x >>> 32) + (18446744073709551615#64) = _; rw [BitVec.sub_eq_add_neg]; rfl] at ex10
  let m11 := advanceRegister c.base 10 m10 .x15 (((x >>> 32) - 1))
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x15 (((x >>> 32) - 1)) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have fr7 : Same c p s m7 := Same.advance h.frame c.base 6 .x14 (word (offset c.a.q))
  have fr8 : Same c p s m8 := Same.advance fr7 c.base 7 .x14 (c.a.connection)
  have fr9 : Same c p s m9 := Same.advance fr8 c.base 8 .x15 (x)
  have fr10 : Same c p s m10 := Same.advance fr9 c.base 9 .x15 ((x >>> 32))
  have fr11 : Same c p s m11 := Same.advance fr10 c.base 10 .x15 (((x >>> 32) - 1))
  have mem : view p m11 = (view p t) := by
    simp only [m11,m10,m9,m8,m7,m6,kept_view,store_view e]
  have saved : Slots c s (view p m11) := by
    simp only [mem]
    exact h.saved
  refine ⟨m11,(r6 (r7 (r8 (r9 (r10 (.done _)))))),⟨⟨l11.stable,fr11,saved⟩,l11.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m11,m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in2,in3]


theorem getSlot (e : Boundary c p s)
    (h : At c p s t (c.base+56))
    (val14 : (view p t).read64 ((c.a.input + 8)) = word (offset c.a.q)) :
    ∃ u, Segment c.base c.caller t (getSlotEvents c) u ∧ At c p s u (c.base+76) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some ((c.a.input + 8)) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m14 := t
  have l14 : Live c p s m14 14 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p14_2 : m14.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok14 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value14 : loadWord p m14 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m14,kept_view,store_view e]
    exact h.saved.state
  let m15 := advanceRegister c.base 14 m14 .x10 (c.a.state)
  obtain ⟨h14,l15⟩ := l14.load (j:=15) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok14 (e.readAligned _ _ ok14) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p14_2)) value14 put10 rfl (by decide) rfl
  have r14 : Recorded c (event c.base 14 (some (c.frame+16,8))) m14 m15 := by
    apply h14.recorded
    change event c.base 14 ((m14.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p14_2]; rfl
  have p15_2 : m15.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok15 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value15 : loadWord p m15 (c.frame+56) = c.a.input := by
    rw [readView]
    simp only [m15,m14,kept_view,store_view e]
    exact h.saved.input
  let m16 := advanceRegister c.base 15 m15 .x11 (c.a.input)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 11) 56 .x11 id rfl ok15 (e.readAligned _ _ ok15) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p15_2)) value15 put11 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.frame+56,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p15_2]; rfl
  have p16_11 : m16.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m16,m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex16 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 16 m16) _ (.Regidx 11) (.Regidx 11) .ADDI (c.a.input) 8
    (reg11 _ _ ((prepare_read (by decide)).trans p16_11)) (put11 _ _)
  let m17 := advanceRegister c.base 16 m16 .x11 ((c.a.input + 8))
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x11 ((c.a.input + 8)) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have p17_11 : m17.regs.get? .x11 = some ((c.a.input + 8)) := by
    simp (disch := decide) only [m17,m16,m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok17 : c.access ((c.a.input + 8)) 8 := ⟨rfl,(.inr .selected)⟩
  have value17 : loadWord p m17 ((c.a.input + 8)) = word (offset c.a.q) := by
    rw [readView]
    simp only [m17,m16,m15,m14,kept_view,store_view e]
    exact val14
  let m18 := advanceRegister c.base 17 m17 .x14 (word (offset c.a.q))
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=(c.a.input + 8)) (a:=(c.a.input + 8)) (word:=word (offset c.a.q)) e
    (.Regidx 11) (.Regidx 14) 0 .x14 id rfl ok17 (e.readAligned _ _ ok17) (by change (c.a.input + 8) + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p17_11)) value17 put14 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some ((c.a.input + 8),8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p17_11]; simp
  have p18_14 : m18.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p18_10 : m18.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex18 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 18 m18) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (offset c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p18_14)) (reg10 _ _ ((prepare_read (by decide)).trans p18_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex18
  let m19 := advanceRegister c.base 18 m18 .x14 (c.a.connection)
  obtain ⟨h18,l19⟩ := l18.writeReg (j:=19) e .x14 (c.a.connection) rfl (by decide) rfl ex18
  have r18 : Recorded c (event c.base 18) m18 m19 := h18.recorded rfl
  have fr15 : Same c p s m15 := Same.advance h.frame c.base 14 .x10 (c.a.state)
  have fr16 : Same c p s m16 := Same.advance fr15 c.base 15 .x11 (c.a.input)
  have fr17 : Same c p s m17 := Same.advance fr16 c.base 16 .x11 ((c.a.input + 8))
  have fr18 : Same c p s m18 := Same.advance fr17 c.base 17 .x14 (word (offset c.a.q))
  have fr19 : Same c p s m19 := Same.advance fr18 c.base 18 .x14 (c.a.connection)
  have mem : view p m19 = (view p t) := by
    simp only [m19,m18,m17,m16,m15,m14,kept_view,store_view e]
  have saved : Slots c s (view p m19) := by
    simp only [mem]
    exact h.saved
  refine ⟨m19,(r14 (r15 (r16 (r17 (r18 (.done _)))))),⟨⟨l19.stable,fr19,saved⟩,l19.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m19,m18,m17,m16,m15,m14,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem readGen (e : Boundary c p s)
    (h : At c p s t (c.base+76))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some ((c.a.input + 8)))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val16 : (view p t).read64 (c.a.connection) = x) :
    ∃ u, Segment c.base c.caller t (readGenEvents c) u ∧ At c p s u (c.base+88) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some ((c.a.input + 8)) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (((x <<< 32) >>> 32)) := by
  let m19 := t
  have l19 : Live c p s m19 19 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p19_14 : m19.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m19,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4]
  have ok19 : c.access (c.a.connection) 8 := ⟨rfl,(.inr .header)⟩
  have value19 : loadWord p m19 (c.a.connection) = x := by
    rw [readView]
    simp only [m19,kept_view,store_view e]
    exact val16
  let m20 := advanceRegister c.base 19 m19 .x15 (x)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.a.connection) (a:=c.a.connection) (word:=x) e
    (.Regidx 14) (.Regidx 15) 0 .x15 id rfl ok19 (e.readAligned _ _ ok19) (by change c.a.connection + 0#64 = _; simp)
    (reg14 _ _ ((prepare_read (by decide)).trans p19_14)) value19 put15 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.a.connection,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x14).map fun a => (a+0#64,8)) = _
    rw [p19_14]; simp
  have p20_15 : m20.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m20,m19,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4]
  have ex20 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 20 m20) _ (.Regidx 15) (.Regidx 15) .SLLI (x) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p20_15)) (put15 _ _)
  let m21 := advanceRegister c.base 20 m20 .x15 ((x <<< 32))
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x15 ((x <<< 32)) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have p21_15 : m21.regs.get? .x15 = some ((x <<< 32)) := by
    simp (disch := decide) only [m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4]
  have ex21 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 21 m21) _ (.Regidx 15) (.Regidx 15) .SRLI ((x <<< 32)) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p21_15)) (put15 _ _)
  let m22 := advanceRegister c.base 21 m21 .x15 (((x <<< 32) >>> 32))
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x15 (((x <<< 32) >>> 32)) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have fr20 : Same c p s m20 := Same.advance h.frame c.base 19 .x15 (x)
  have fr21 : Same c p s m21 := Same.advance fr20 c.base 20 .x15 ((x <<< 32))
  have fr22 : Same c p s m22 := Same.advance fr21 c.base 21 .x15 (((x <<< 32) >>> 32))
  have mem : view p m22 = (view p t) := by
    simp only [m22,m21,m20,m19,kept_view,store_view e]
  have saved : Slots c s (view p m22) := by
    simp only [mem]
    exact h.saved
  refine ⟨m22,(r19 (r20 (r21 (.done _)))),⟨⟨l22.stable,fr22,saved⟩,l22.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4]


theorem seven (e : Boundary c p s)
    (h : At c p s t (c.base+88))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some ((c.a.input + 8)))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (x)) :
    ∃ u, Segment c.base c.caller t (sevenEvents c) u ∧ At c p s u (c.base+92) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some ((c.a.input + 8)) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (x) ∧
      u.regs.get? .x16 = some ((7#64)) := by
  let m22 := t
  have l22 : Live c p s m22 22 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex22 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 22 m22) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 7
    rfl (put16 _ _)
  let m23 := advanceRegister c.base 22 m22 .x16 ((7#64))
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x16 ((7#64)) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have fr23 : Same c p s m23 := Same.advance h.frame c.base 22 .x16 ((7#64))
  have mem : view p m23 = (view p t) := by
    simp only [m23,m22,kept_view,store_view e]
  have saved : Slots c s (view p m23) := by
    simp only [mem]
    exact h.saved
  refine ⟨m23,(r22 (.done _)),⟨⟨l23.stable,fr23,saved⟩,l23.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m23,m22,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5]


theorem prepareMark (e : Boundary c p s)
    (h : At c p s t (c.base+92))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some ((c.a.input + 8)))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (x))
    (in6 : t.regs.get? .x16 = some (y)) :
    ∃ u, Segment c.base c.caller t (prepareMarkEvents c) u ∧ At c p s u (c.base+100) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some ((c.a.input + 8)) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some ((x + (y <<< 32))) := by
  let m23 := t
  have l23 : Live c p s m23 23 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p23_16 : m23.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]
  have ex23 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 23 m23) _ (.Regidx 16) (.Regidx 16) .SLLI (y) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p23_16)) (put16 _ _)
  let m24 := advanceRegister c.base 23 m23 .x16 ((y <<< 32))
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x16 ((y <<< 32)) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have p24_15 : m24.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]
  have p24_16 : m24.regs.get? .x16 = some ((y <<< 32)) := by
    simp (disch := decide) only [m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]
  have ex24 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 24 m24) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .ADD (x) ((y <<< 32))
    (reg15 _ _ ((prepare_read (by decide)).trans p24_15)) (reg16 _ _ ((prepare_read (by decide)).trans p24_16)) (put15 _ _)
  let m25 := advanceRegister c.base 24 m24 .x15 ((x + (y <<< 32)))
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x15 ((x + (y <<< 32))) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have fr24 : Same c p s m24 := Same.advance h.frame c.base 23 .x16 ((y <<< 32))
  have fr25 : Same c p s m25 := Same.advance fr24 c.base 24 .x15 ((x + (y <<< 32)))
  have mem : view p m25 = (view p t) := by
    simp only [m25,m24,m23,kept_view,store_view e]
  have saved : Slots c s (view p m25) := by
    simp only [mem]
    exact h.saved
  refine ⟨m25,(r23 (r24 (.done _))),⟨⟨l25.stable,fr25,saved⟩,l25.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m25,m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]


theorem mark (e : Boundary c p s)
    (h : At c p s t (c.base+100))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some ((c.a.input + 8)))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (x)) :
    ∃ u, Segment c.base c.caller t (markEvents c) u ∧ At c p s u (c.base+108) ∧
      (view p u) = ((view p t).write64 (c.a.connection) (x)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some ((c.a.input + 8)) ∧
      u.regs.get? .x12 = some (c.frame+48) := by
  let m25 := t
  have l25 : Live c p s m25 25 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p25_14 : m25.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m25,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5]
  have p25_15 : m25.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m25,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5]
  have ok25 : c.writable (c.a.connection) := (.inr .header)
  let m26 := storeAdvanced p c.base 25 m25 (c.a.connection) (x)
  obtain ⟨h25,l26⟩ := l25.store (j:=26) (ptr:=c.a.connection) (a:=c.a.connection) (word:=x) e
    (.Regidx 15) (.Regidx 14) 0 rfl ok25 (e.writeAligned _ ok25) (by change c.a.connection + 0#64 = _; simp)
    (reg14 _ _ ((prepare_read (by decide)).trans p25_14)) (reg15 _ _ ((prepare_read (by decide)).trans p25_15)) rfl
  have r25 : Recorded c (event c.base 25 (some (c.a.connection,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x14).map fun a => (a+0#64,8)) = _
    rw [p25_14]; simp
  have p26_2 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,m25,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5]
  have ex26 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 26 m26) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 48
    (read_x2 _ _ ((prepare_read (by decide)).trans p26_2)) (put12 _ _)
  let m27 := advanceRegister c.base 26 m26 .x12 (c.frame+48)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x12 (c.frame+48) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have fr26 : Same c p s m26 := store_frame e h.frame ok25
  have fr27 : Same c p s m27 := Same.advance fr26 c.base 26 .x12 (c.frame+48)
  have mem : view p m27 = ((view p t).write64 (c.a.connection) (x)) := by
    simp only [m27,m26,m25,kept_view,store_view e]
  have saved : Slots c s (view p m27) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    symm
    exact (Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection)
      (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy)
        (Args.writesData (Args.edit e.geometry .header hx))))).symm
  refine ⟨m27,(r25 (r26 (.done _))),⟨⟨l27.stable,fr27,saved⟩,l27.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m27,m26,m25,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5]


theorem notifyArgs (e : Boundary c p s)
    (h : At c p s t (c.base+112))
    (val27 : (view p t).read64 (c.a.input+8) = word (offset c.a.q)) :
    ∃ u, Segment c.base c.caller t (notifyArgsEvents c) u ∧ At c p s u (c.base+136) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.connection) ∧
      u.regs.get? .x11 = some (c.a.actions) ∧
      u.regs.get? .x12 = some (c.frame+48) := by
  have addr : c.a.state + word (offset c.a.q) = c.a.connection := rfl
  let m28 := t
  have l28 : Live c p s m28 28 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p28_2 : m28.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok28 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value28 : loadWord p m28 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m28,kept_view,store_view e]
    exact h.saved.state
  let m29 := advanceRegister c.base 28 m28 .x10 (c.a.state)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok28 (e.readAligned _ _ ok28) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p28_2)) value28 put10 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.frame+16,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p28_2]; rfl
  have p29_2 : m29.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok29 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value29 : loadWord p m29 (c.frame+56) = c.a.input := by
    rw [readView]
    simp only [m29,m28,kept_view,store_view e]
    exact h.saved.input
  let m30 := advanceRegister c.base 29 m29 .x11 (c.a.input)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 11) 56 .x11 id rfl ok29 (e.readAligned _ _ ok29) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p29_2)) value29 put11 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+56,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p29_2]; rfl
  have p30_11 : m30.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok30 : c.access (c.a.input+8) 8 := ⟨rfl,(.inr .selected)⟩
  have value30 : loadWord p m30 (c.a.input+8) = word (offset c.a.q) := by
    rw [readView]
    simp only [m30,m29,m28,kept_view,store_view e]
    exact val27
  let m31 := advanceRegister c.base 30 m30 .x14 (word (offset c.a.q))
  obtain ⟨h30,l31⟩ := l30.load (j:=31) (ptr:=c.a.input) (a:=c.a.input+8) (word:=word (offset c.a.q)) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok30 (e.readAligned _ _ ok30) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p30_11)) value30 put14 rfl (by decide) rfl
  have r30 : Recorded c (event c.base 30 (some (c.a.input+8,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p30_11]; rfl
  have p31_10 : m31.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p31_14 : m31.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex31 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 31 m31) _ (.Regidx 10) (.Regidx 14) (.Regidx 10) .ADD (c.a.state) (word (offset c.a.q))
    (reg10 _ _ ((prepare_read (by decide)).trans p31_10)) (reg14 _ _ ((prepare_read (by decide)).trans p31_14)) (put10 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex31
  let m32 := advanceRegister c.base 31 m31 .x10 (c.a.connection)
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x10 (c.a.connection) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have p32_2 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok32 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value32 : loadWord p m32 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m32,m31,m30,m29,m28,kept_view,store_view e]
    exact h.saved.actions
  let m33 := advanceRegister c.base 32 m32 .x11 (c.a.actions)
  obtain ⟨h32,l33⟩ := l32.load (j:=33) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok32 (e.readAligned _ _ ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p32_2)) value32 put11 rfl (by decide) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+24,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p32_2]; rfl
  have p33_2 : m33.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex33 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 33 m33) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 48
    (read_x2 _ _ ((prepare_read (by decide)).trans p33_2)) (put12 _ _)
  let m34 := advanceRegister c.base 33 m33 .x12 (c.frame+48)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x12 (c.frame+48) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have fr29 : Same c p s m29 := Same.advance h.frame c.base 28 .x10 (c.a.state)
  have fr30 : Same c p s m30 := Same.advance fr29 c.base 29 .x11 (c.a.input)
  have fr31 : Same c p s m31 := Same.advance fr30 c.base 30 .x14 (word (offset c.a.q))
  have fr32 : Same c p s m32 := Same.advance fr31 c.base 31 .x10 (c.a.connection)
  have fr33 : Same c p s m33 := Same.advance fr32 c.base 32 .x11 (c.a.actions)
  have fr34 : Same c p s m34 := Same.advance fr33 c.base 33 .x12 (c.frame+48)
  have mem : view p m34 = (view p t) := by
    simp only [m34,m33,m32,m31,m30,m29,m28,kept_view,store_view e]
  have saved : Slots c s (view p m34) := by
    simp only [mem]
    exact h.saved
  refine ⟨m34,(r28 (r29 (r30 (r31 (r32 (r33 (.done _))))))),⟨⟨l34.stable,fr34,saved⟩,l34.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.ConnClose.RISCV64
