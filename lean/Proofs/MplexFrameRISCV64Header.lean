import Models.MplexFrameRISCV64Events
import Proofs.MplexFrameRISCV64Scratch
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem getLength (e : Boundary c p s)
    (h : At c p s t (c.base+24))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (val4 : (view p t).read64 (c.a.input) = word (offset c.a.q))
    (val6 : (view p t).read64 (c.a.input+16) = c.a.q.length) :
    ∃ u, Segment c.base c.caller t (getLengthEvents c) u ∧ At c p s u (c.base+48) ∧
      (view p u) = ((view p t).write64 (c.frame+48) (word (offset c.a.q))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x14 = some (word (offset c.a.q)) ∧
      u.regs.get? .x15 = some (c.a.q.length) ∧
      u.regs.get? .x16 = some ((((1#64) <<< 20) + 1)) := by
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
  have p8_11 : m8.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ok8 : c.access (c.a.input+16) 8 := ⟨rfl,(.inr .length)⟩
  have value8 : loadWord p m8 (c.a.input+16) = c.a.q.length := by
    rw [readView]
    simp only [m8,m7,m6,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry .length hy)))]
    exact val6
  let m9 := advanceRegister c.base 8 m8 .x15 (c.a.q.length)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.length) e
    (.Regidx 11) (.Regidx 15) 16 .x15 id rfl ok8 (e.readAligned _ _ ok8) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p8_11)) value8 put15 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.a.input+16,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x11).map fun a => (a+16#64,8)) = _
    rw [p8_11]; rfl
  have ex9 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 9 m9) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 1
    rfl (put16 _ _)
  let m10 := advanceRegister c.base 9 m9 .x16 ((1#64))
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x16 ((1#64)) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have p10_16 : m10.regs.get? .x16 = some ((1#64)) := by
    simp (disch := decide) only [m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex10 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 10 m10) _ (.Regidx 16) (.Regidx 16) .SLLI ((1#64)) 20
    (reg16 _ _ ((prepare_read (by decide)).trans p10_16)) (put16 _ _)
  let m11 := advanceRegister c.base 10 m10 .x16 (((1#64) <<< 20))
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x16 (((1#64) <<< 20)) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have p11_16 : m11.regs.get? .x16 = some (((1#64) <<< 20)) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex11 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 11 m11) _ (.Regidx 16) (.Regidx 16) .ADDI (((1#64) <<< 20)) 1
    (reg16 _ _ ((prepare_read (by decide)).trans p11_16)) (put16 _ _)
  let m12 := advanceRegister c.base 11 m11 .x16 ((((1#64) <<< 20) + 1))
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x16 ((((1#64) <<< 20) + 1)) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have fr7 : Same c p s m7 := Same.advance h.frame c.base 6 .x14 (word (offset c.a.q))
  have fr8 : Same c p s m8 := store_frame e fr7 ok7
  have fr9 : Same c p s m9 := Same.advance fr8 c.base 8 .x15 (c.a.q.length)
  have fr10 : Same c p s m10 := Same.advance fr9 c.base 9 .x16 ((1#64))
  have fr11 : Same c p s m11 := Same.advance fr10 c.base 10 .x16 (((1#64) <<< 20))
  have fr12 : Same c p s m12 := Same.advance fr11 c.base 11 .x16 ((((1#64) <<< 20) + 1))
  have mem : view p m12 = ((view p t).write64 (c.frame+48) (word (offset c.a.q))) := by
    simp only [m12,m11,m10,m9,m8,m7,m6,kept_view,store_view e]
  have saved : Slots c s (view p m12) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 48 (by decide) (by decide) (by decide) (word (offset c.a.q)))
  refine ⟨m12,(r6 (r7 (r8 (r9 (r10 (r11 (.done _))))))),⟨⟨l12.stable,fr12,saved⟩,l12.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]


theorem getID (e : Boundary c p s)
    (h : At c p s t (c.base+52))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in4 : t.regs.get? .x14 = some (word (offset c.a.q)))
    (in5 : t.regs.get? .x15 = some (c.a.q.length))
    (val11 : (view p t).read64 (c.a.input+8) = c.a.q.header) :
    ∃ u, Segment c.base c.caller t (getIDEvents c) u ∧ At c p s u (c.base+60) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x14 = some (word (offset c.a.q)) ∧
      u.regs.get? .x15 = some (c.a.q.length) ∧
      u.regs.get? .x16 = some ((c.a.q.header >>> 31)) := by
  let m13 := t
  have l13 : Live c p s m13 13 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p13_11 : m13.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5]
  have ok13 : c.access (c.a.input+8) 8 := ⟨rfl,(.inr .header)⟩
  have value13 : loadWord p m13 (c.a.input+8) = c.a.q.header := by
    rw [readView]
    simp only [m13,kept_view,store_view e]
    exact val11
  let m14 := advanceRegister c.base 13 m13 .x16 (c.a.q.header)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.a.input) (a:=c.a.input+8) (word:=c.a.q.header) e
    (.Regidx 11) (.Regidx 16) 8 .x16 id rfl ok13 (e.readAligned _ _ ok13) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p13_11)) value13 put16 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.a.input+8,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p13_11]; rfl
  have p14_16 : m14.regs.get? .x16 = some (c.a.q.header) := by
    simp (disch := decide) only [m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5]
  have ex14 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 14 m14) _ (.Regidx 16) (.Regidx 16) .SRLI (c.a.q.header) 31
    (reg16 _ _ ((prepare_read (by decide)).trans p14_16)) (put16 _ _)
  let m15 := advanceRegister c.base 14 m14 .x16 ((c.a.q.header >>> 31))
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x16 ((c.a.q.header >>> 31)) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have fr14 : Same c p s m14 := Same.advance h.frame c.base 13 .x16 (c.a.q.header)
  have fr15 : Same c p s m15 := Same.advance fr14 c.base 14 .x16 ((c.a.q.header >>> 31))
  have mem : view p m15 = (view p t) := by
    simp only [m15,m14,m13,kept_view,store_view e]
  have saved : Slots c s (view p m15) := by
    simp only [mem]
    exact h.saved
  refine ⟨m15,(r13 (r14 (.done _))),⟨⟨l15.stable,fr15,saved⟩,l15.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5]


theorem getFlag (e : Boundary c p s)
    (h : At c p s t (c.base+64))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in4 : t.regs.get? .x14 = some (word (offset c.a.q)))
    (in5 : t.regs.get? .x15 = some (c.a.q.length))
    (val14 : (view p t).read64 (c.a.input+8) = c.a.q.header) :
    ∃ u, Segment c.base c.caller t (getFlagEvents c) u ∧ At c p s u (c.base+72) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x14 = some (word (offset c.a.q)) ∧
      u.regs.get? .x15 = some (c.a.q.length) ∧
      u.regs.get? .x16 = some ((c.a.q.header &&& 7)) := by
  let m16 := t
  have l16 : Live c p s m16 16 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p16_11 : m16.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5]
  have ok16 : c.access (c.a.input+8) 8 := ⟨rfl,(.inr .header)⟩
  have value16 : loadWord p m16 (c.a.input+8) = c.a.q.header := by
    rw [readView]
    simp only [m16,kept_view,store_view e]
    exact val14
  let m17 := advanceRegister c.base 16 m16 .x16 (c.a.q.header)
  obtain ⟨h16,l17⟩ := l16.load (j:=17) (ptr:=c.a.input) (a:=c.a.input+8) (word:=c.a.q.header) e
    (.Regidx 11) (.Regidx 16) 8 .x16 id rfl ok16 (e.readAligned _ _ ok16) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p16_11)) value16 put16 rfl (by decide) rfl
  have r16 : Recorded c (event c.base 16 (some (c.a.input+8,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p16_11]; rfl
  have p17_16 : m17.regs.get? .x16 = some (c.a.q.header) := by
    simp (disch := decide) only [m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5]
  have ex17 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 17 m17) _ (.Regidx 16) (.Regidx 16) .ANDI (c.a.q.header) 7
    (reg16 _ _ ((prepare_read (by decide)).trans p17_16)) (put16 _ _)
  let m18 := advanceRegister c.base 17 m17 .x16 ((c.a.q.header &&& 7))
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x16 ((c.a.q.header &&& 7)) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have fr17 : Same c p s m17 := Same.advance h.frame c.base 16 .x16 (c.a.q.header)
  have fr18 : Same c p s m18 := Same.advance fr17 c.base 17 .x16 ((c.a.q.header &&& 7))
  have mem : view p m18 = (view p t) := by
    simp only [m18,m17,m16,kept_view,store_view e]
  have saved : Slots c s (view p m18) := by
    simp only [mem]
    exact h.saved
  refine ⟨m18,(r16 (r17 (.done _))),⟨⟨l18.stable,fr18,saved⟩,l18.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m18,m17,m16,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5]


theorem initFrame (e : Boundary c p s)
    (h : At c p s t (c.base+80))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in4 : t.regs.get? .x14 = some (word (offset c.a.q)))
    (in5 : t.regs.get? .x15 = some (c.a.q.length))
    (in6 : t.regs.get? .x16 = some (x)) :
    ∃ u, Segment c.base c.caller t (initFrameEvents c) u ∧ At c p s u (c.base+104) ∧
      (view p u) = ((((view p t).write64 (c.a.connection+1472) (c.a.q.length)).write64 (c.a.connection+1464) ((-1#64))).write64 (c.a.connection+1480) ((0#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some (x) := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m20 := t
  have l20 : Live c p s m20 20 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p20_14 : m20.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]
  have p20_10 : m20.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]
  have ex20 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 20 m20) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (offset c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p20_14)) (reg10 _ _ ((prepare_read (by decide)).trans p20_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex20
  let m21 := advanceRegister c.base 20 m20 .x14 (c.a.connection)
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x14 (c.a.connection) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have p21_14 : m21.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]
  have p21_15 : m21.regs.get? .x15 = some (c.a.q.length) := by
    simp (disch := decide) only [m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]
  have ok21 : c.writable (c.a.connection+1472) := (.inr (.field (i:=1472) (by decide)))
  let m22 := storeAdvanced p c.base 21 m21 (c.a.connection+1472) (c.a.q.length)
  obtain ⟨h21,l22⟩ := l21.store (j:=22) (ptr:=c.a.connection) (a:=c.a.connection+1472) (word:=c.a.q.length) e
    (.Regidx 15) (.Regidx 14) 1472 rfl ok21 (e.writeAligned _ ok21) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p21_14)) (reg15 _ _ ((prepare_read (by decide)).trans p21_15)) rfl
  have r21 : Recorded c (event c.base 21 (some (c.a.connection+1472,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x14).map fun a => (a+1472#64,8)) = _
    rw [p21_14]; rfl
  have ex22 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 22 m22) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 4095
    rfl (put17 _ _)
  let m23 := advanceRegister c.base 22 m22 .x17 ((-1#64))
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x17 ((-1#64)) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have p23_14 : m23.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m23,m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]
  have p23_17 : m23.regs.get? .x17 = some ((-1#64)) := by
    simp (disch := decide) only [m23,m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]
  have ok23 : c.writable (c.a.connection+1464) := (.inr (.field (i:=1464) (by decide)))
  let m24 := storeAdvanced p c.base 23 m23 (c.a.connection+1464) ((-1#64))
  obtain ⟨h23,l24⟩ := l23.store (j:=24) (ptr:=c.a.connection) (a:=c.a.connection+1464) (word:=(-1#64)) e
    (.Regidx 17) (.Regidx 14) 1464 rfl ok23 (e.writeAligned _ ok23) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p23_14)) (reg17 _ _ ((prepare_read (by decide)).trans p23_17)) rfl
  have r23 : Recorded c (event c.base 23 (some (c.a.connection+1464,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x14).map fun a => (a+1464#64,8)) = _
    rw [p23_14]; rfl
  have ex24 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 24 m24) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 0
    rfl (put17 _ _)
  have same24 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same24] at ex24
  let m25 := advanceRegister c.base 24 m24 .x17 ((0#64))
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x17 ((0#64)) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have p25_14 : m25.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]
  have p25_17 : m25.regs.get? .x17 = some ((0#64)) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]
  have ok25 : c.writable (c.a.connection+1480) := (.inr (.field (i:=1480) (by decide)))
  let m26 := storeAdvanced p c.base 25 m25 (c.a.connection+1480) ((0#64))
  obtain ⟨h25,l26⟩ := l25.store (j:=26) (ptr:=c.a.connection) (a:=c.a.connection+1480) (word:=(0#64)) e
    (.Regidx 17) (.Regidx 14) 1480 rfl ok25 (e.writeAligned _ ok25) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p25_14)) (reg17 _ _ ((prepare_read (by decide)).trans p25_17)) rfl
  have r25 : Recorded c (event c.base 25 (some (c.a.connection+1480,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x14).map fun a => (a+1480#64,8)) = _
    rw [p25_14]; rfl
  have fr21 : Same c p s m21 := Same.advance h.frame c.base 20 .x14 (c.a.connection)
  have fr22 : Same c p s m22 := store_frame e fr21 ok21
  have fr23 : Same c p s m23 := Same.advance fr22 c.base 22 .x17 ((-1#64))
  have fr24 : Same c p s m24 := store_frame e fr23 ok23
  have fr25 : Same c p s m25 := Same.advance fr24 c.base 24 .x17 ((0#64))
  have fr26 : Same c p s m26 := store_frame e fr25 ok25
  have mem : view p m26 = ((((view p t).write64 (c.a.connection+1472) (c.a.q.length)).write64 (c.a.connection+1464) ((-1#64))).write64 (c.a.connection+1480) ((0#64))) := by
    simp only [m26,m25,m24,m23,m22,m21,m20,kept_view,store_view e]
  have saved : Slots c s (view p m26) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1480) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1480) (by decide)) hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1464) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1464) (by decide)) hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1472) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1472) (by decide)) hx))))]
  refine ⟨m26,(r20 (r21 (r22 (r23 (r24 (r25 (.done _))))))),⟨⟨l26.stable,fr26,saved⟩,l26.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in5,in6]


theorem findArgs (e : Boundary c p s)
    (h : At c p s t (c.base+104))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in6 : t.regs.get? .x16 = some (x))
    (fit1520 : ∀ y, covers (c.a.connection+1520) 8 y → covers c.a.state c.a.extent y)
    (val23 : (view p t).read64 (c.a.connection+1520) = y)
    (val25 : (view p t).read64 (c.a.input+8) = c.a.q.header) :
    ∃ u, Segment c.base c.caller t (findArgsEvents c) u ∧ At c p s u (c.base+140) ∧
      (view p u) = ((((view p t).write64 (c.frame+64) (y)).write64 (c.frame+72) ((c.a.q.header >>> 3))).write64 (c.frame+80) ((x &&& 1))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+64) ∧
      u.regs.get? .x12 = some (c.frame+88) := by
  let m26 := t
  have l26 : Live c p s m26 26 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p26_14 : m26.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]
  have ok26 : c.access (c.a.connection+1520) 8 := ⟨rfl,(.inr (.stateWord fit1520))⟩
  have value26 : loadWord p m26 (c.a.connection+1520) = y := by
    rw [readView]
    simp only [m26,kept_view,store_view e]
    exact val23
  let m27 := advanceRegister c.base 26 m26 .x15 (y)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.a.connection) (a:=c.a.connection+1520) (word:=y) e
    (.Regidx 14) (.Regidx 15) 1520 .x15 id rfl ok26 (e.readAligned _ _ ok26) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p26_14)) value26 put15 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.a.connection+1520,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x14).map fun a => (a+1520#64,8)) = _
    rw [p26_14]; rfl
  have p27_2 : m27.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]
  have p27_15 : m27.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]
  have ok27 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m28 := storeAdvanced p c.base 27 m27 (c.frame+64) (y)
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (ptr:=c.frame) (a:=c.frame+64) (word:=y) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok27 (e.writeAligned _ ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p27_2)) (reg15 _ _ ((prepare_read (by decide)).trans p27_15)) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+64,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p27_2]; rfl
  have p28_11 : m28.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]
  have ok28 : c.access (c.a.input+8) 8 := ⟨rfl,(.inr .header)⟩
  have value28 : loadWord p m28 (c.a.input+8) = c.a.q.header := by
    rw [readView]
    simp only [m28,m27,m26,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.input+8) (keepStore _ _ (p:=c.frame+64) (fun y hx hy => e.stackApart y (e.slot _ ⟨64,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry .header hy)))]
    exact val25
  let m29 := advanceRegister c.base 28 m28 .x15 (c.a.q.header)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.a.input) (a:=c.a.input+8) (word:=c.a.q.header) e
    (.Regidx 11) (.Regidx 15) 8 .x15 id rfl ok28 (e.readAligned _ _ ok28) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p28_11)) value28 put15 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.a.input+8,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p28_11]; rfl
  have p29_15 : m29.regs.get? .x15 = some (c.a.q.header) := by
    simp (disch := decide) only [m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]
  have ex29 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 29 m29) _ (.Regidx 15) (.Regidx 15) .SRLI (c.a.q.header) 3
    (reg15 _ _ ((prepare_read (by decide)).trans p29_15)) (put15 _ _)
  let m30 := advanceRegister c.base 29 m29 .x15 ((c.a.q.header >>> 3))
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x15 ((c.a.q.header >>> 3)) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have p30_2 : m30.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]
  have p30_15 : m30.regs.get? .x15 = some ((c.a.q.header >>> 3)) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]
  have ok30 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m31 := storeAdvanced p c.base 30 m30 (c.frame+72) ((c.a.q.header >>> 3))
  obtain ⟨h30,l31⟩ := l30.store (j:=31) (ptr:=c.frame) (a:=c.frame+72) (word:=(c.a.q.header >>> 3)) e
    (.Regidx 15) (.Regidx 2) 72 rfl ok30 (e.writeAligned _ ok30) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p30_2)) (reg15 _ _ ((prepare_read (by decide)).trans p30_15)) rfl
  have r30 : Recorded c (event c.base 30 (some (c.frame+72,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p30_2]; rfl
  have p31_16 : m31.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]
  have ex31 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 31 m31) _ (.Regidx 16) (.Regidx 16) .ANDI (x) 1
    (reg16 _ _ ((prepare_read (by decide)).trans p31_16)) (put16 _ _)
  let m32 := advanceRegister c.base 31 m31 .x16 ((x &&& 1))
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x16 ((x &&& 1)) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have p32_2 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]
  have p32_16 : m32.regs.get? .x16 = some ((x &&& 1)) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]
  have ok32 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,by decide,rfl⟩)
  let m33 := storeAdvanced p c.base 32 m32 (c.frame+80) ((x &&& 1))
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (ptr:=c.frame) (a:=c.frame+80) (word:=(x &&& 1)) e
    (.Regidx 16) (.Regidx 2) 80 rfl ok32 (e.writeAligned _ ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p32_2)) (reg16 _ _ ((prepare_read (by decide)).trans p32_16)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+80,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p32_2]; rfl
  have p33_2 : m33.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]
  have ex33 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 33 m33) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p33_2)) (put11 _ _)
  let m34 := advanceRegister c.base 33 m33 .x11 (c.frame+64)
  obtain ⟨h33,l34⟩ := l33.writeReg (j:=34) e .x11 (c.frame+64) rfl (by decide) rfl ex33
  have r33 : Recorded c (event c.base 33) m33 m34 := h33.recorded rfl
  have p34_2 : m34.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]
  have ex34 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 34 m34) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 88
    (read_x2 _ _ ((prepare_read (by decide)).trans p34_2)) (put12 _ _)
  let m35 := advanceRegister c.base 34 m34 .x12 (c.frame+88)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x12 (c.frame+88) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have fr27 : Same c p s m27 := Same.advance h.frame c.base 26 .x15 (y)
  have fr28 : Same c p s m28 := store_frame e fr27 ok27
  have fr29 : Same c p s m29 := Same.advance fr28 c.base 28 .x15 (c.a.q.header)
  have fr30 : Same c p s m30 := Same.advance fr29 c.base 29 .x15 ((c.a.q.header >>> 3))
  have fr31 : Same c p s m31 := store_frame e fr30 ok30
  have fr32 : Same c p s m32 := Same.advance fr31 c.base 31 .x16 ((x &&& 1))
  have fr33 : Same c p s m33 := store_frame e fr32 ok32
  have fr34 : Same c p s m34 := Same.advance fr33 c.base 33 .x11 (c.frame+64)
  have fr35 : Same c p s m35 := Same.advance fr34 c.base 34 .x12 (c.frame+88)
  have mem : view p m35 = ((((view p t).write64 (c.frame+64) (y)).write64 (c.frame+72) ((c.a.q.header >>> 3))).write64 (c.frame+80) ((x &&& 1))) := by
    simp only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,kept_view,store_view e]
  have saved : Slots c s (view p m35) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (y)) 72 (by decide) (by decide) (by decide) ((c.a.q.header >>> 3))) 80 (by decide) (by decide) (by decide) ((x &&& 1)))
  refine ⟨m35,(r26 (r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (.done _)))))))))),⟨⟨l35.stable,fr35,saved⟩,l35.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in4,in6]


end Libp2p.MplexFrame.RISCV64
