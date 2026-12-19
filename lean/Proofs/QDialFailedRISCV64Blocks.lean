import Models.QDialFailedRISCV64Events
import Proofs.QDialFailedRISCV64Scratch
noncomputable section

namespace Libp2p.QDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem searchArgs (e : Boundary c p s)
    (h : At c p s t (c.base+24))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input)) :
    ∃ u, Segment c.base c.caller t (searchArgsEvents c) u ∧ At c p s u (c.base+28) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x12 = some (c.frame+48) := by
  let m6 := t
  have l6 : Live c p s m6 6 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p6_2 : m6.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex6 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 6 m6) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 48
    (read_x2 _ _ ((prepare_read (by decide)).trans p6_2)) (put12 _ _)
  let m7 := advanceRegister c.base 6 m6 .x12 (c.frame+48)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x12 (c.frame+48) rfl (by decide) rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have fr7 : Same c p s m7 := Same.advance h.frame c.base 6 .x12 (c.frame+48)
  have mem : view p m7 = (view p t) := by
    simp only [m7,m6,kept_view,store_view e]
  have saved : Slots c s (view p m7) := by
    simp only [mem]
    exact h.saved
  refine ⟨m7,(r6 (.done _)),⟨⟨l7.stable,fr7,saved⟩,l7.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]


theorem loadOffset (e : Boundary c p s)
    (h : At c p s t (c.base+32))
    (val6 : (view p t).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment c.base c.caller t (loadOffsetEvents c) u ∧ At c p s u (c.base+36) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (word (offset c.a.q)) := by
  let m8 := t
  have l8 : Live c p s m8 8 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p8_2 : m8.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok8 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value8 : loadWord p m8 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m8,kept_view,store_view e]
    exact val6
  let m9 := advanceRegister c.base 8 m8 .x14 (word (offset c.a.q))
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok8 (e.readAligned _ _ ok8) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p8_2)) value8 put14 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.frame+48,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p8_2]; rfl
  have fr9 : Same c p s m9 := Same.advance h.frame c.base 8 .x14 (word (offset c.a.q))
  have mem : view p m9 = (view p t) := by
    simp only [m9,m8,kept_view,store_view e]
  have saved : Slots c s (view p m9) := by
    simp only [mem]
    exact h.saved
  refine ⟨m9,(r8 (.done _)),⟨⟨l9.stable,fr9,saved⟩,l9.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem connection (e : Boundary c p s)
    (h : At c p s t (c.base+40))
    (in4 : t.regs.get? .x14 = some (word (offset c.a.q))) :
    ∃ u, Segment c.base c.caller t (connectionEvents c) u ∧ At c p s u (c.base+48) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m10 := t
  have l10 : Live c p s m10 10 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p10_2 : m10.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok10 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value10 : loadWord p m10 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m10,kept_view,store_view e]
    exact h.saved.state
  let m11 := advanceRegister c.base 10 m10 .x10 (c.a.state)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok10 (e.readAligned _ _ ok10) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p10_2)) value10 put10 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+16,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p10_2]; rfl
  have p11_14 : m11.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p11_10 : m11.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex11 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 11 m11) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (offset c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p11_14)) (reg10 _ _ ((prepare_read (by decide)).trans p11_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex11
  let m12 := advanceRegister c.base 11 m11 .x14 (c.a.connection)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x14 (c.a.connection) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have fr11 : Same c p s m11 := Same.advance h.frame c.base 10 .x10 (c.a.state)
  have fr12 : Same c p s m12 := Same.advance fr11 c.base 11 .x14 (c.a.connection)
  have mem : view p m12 = (view p t) := by
    simp only [m12,m11,m10,kept_view,store_view e]
  have saved : Slots c s (view p m12) := by
    simp only [mem]
    exact h.saved
  refine ⟨m12,(r10 (r11 (.done _))),⟨⟨l12.stable,fr12,saved⟩,l12.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m12,m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem flagWord (e : Boundary c p s) (hit : offset c.a.q ≠ 0)
    (h : At c p s t (c.base+48))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val10 : (view p t).read64 (c.a.connection+8) = x) :
    ∃ u, Segment c.base c.caller t (flagWordEvents c) u ∧ At c p s u (c.base+56) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some ((x &&& 1024)) := by
  let m12 := t
  have l12 : Live c p s m12 12 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p12_14 : m12.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ok12 : c.access (c.a.connection+8) 8 := ⟨rfl,(.inr (.flags hit))⟩
  have value12 : loadWord p m12 (c.a.connection+8) = x := by
    rw [readView]
    simp only [m12,kept_view,store_view e]
    exact val10
  let m13 := advanceRegister c.base 12 m12 .x16 (x)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.a.connection) (a:=c.a.connection+8) (word:=x) e
    (.Regidx 14) (.Regidx 16) 8 .x16 id rfl ok12 (e.readAligned _ _ ok12) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p12_14)) value12 put16 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.a.connection+8,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x14).map fun a => (a+8#64,8)) = _
    rw [p12_14]; rfl
  have p13_16 : m13.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m13,m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex13 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 13 m13) _ (.Regidx 16) (.Regidx 16) .ANDI (x) 1024
    (reg16 _ _ ((prepare_read (by decide)).trans p13_16)) (put16 _ _)
  let m14 := advanceRegister c.base 13 m13 .x16 ((x &&& 1024))
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x16 ((x &&& 1024)) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have fr13 : Same c p s m13 := Same.advance h.frame c.base 12 .x16 (x)
  have fr14 : Same c p s m14 := Same.advance fr13 c.base 13 .x16 ((x &&& 1024))
  have mem : view p m14 = (view p t) := by
    simp only [m14,m13,m12,kept_view,store_view e]
  have saved : Slots c s (view p m14) := by
    simp only [mem]
    exact h.saved
  refine ⟨m14,(r12 (r13 (.done _))),⟨⟨l14.stable,fr14,saved⟩,l14.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m14,m13,m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]


theorem header (e : Boundary c p s) (hit : offset c.a.q ≠ 0)
    (h : At c p s t (c.base+60))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val13 : (view p t).read64 (c.a.connection) = x) :
    ∃ u, Segment c.base c.caller t (headerEvents c) u ∧ At c p s u (c.base+68) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x15 = some ((x >>> 32)) := by
  let m15 := t
  have l15 : Live c p s m15 15 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p15_14 : m15.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ok15 : c.access (c.a.connection) 8 := ⟨rfl,(.inr (.header hit))⟩
  have value15 : loadWord p m15 (c.a.connection) = x := by
    rw [readView]
    simp only [m15,kept_view,store_view e]
    exact val13
  let m16 := advanceRegister c.base 15 m15 .x15 (x)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.a.connection) (a:=c.a.connection) (word:=x) e
    (.Regidx 14) (.Regidx 15) 0 .x15 id rfl ok15 (e.readAligned _ _ ok15) (by change c.a.connection + 0#64 = _; simp)
    (reg14 _ _ ((prepare_read (by decide)).trans p15_14)) value15 put15 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.a.connection,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x14).map fun a => (a+0#64,8)) = _
    rw [p15_14]; simp
  have p16_15 : m16.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex16 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 16 m16) _ (.Regidx 15) (.Regidx 15) .SRLI (x) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p16_15)) (put15 _ _)
  let m17 := advanceRegister c.base 16 m16 .x15 ((x >>> 32))
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x15 ((x >>> 32)) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have fr16 : Same c p s m16 := Same.advance h.frame c.base 15 .x15 (x)
  have fr17 : Same c p s m17 := Same.advance fr16 c.base 16 .x15 ((x >>> 32))
  have mem : view p m17 = (view p t) := by
    simp only [m17,m16,m15,kept_view,store_view e]
  have saved : Slots c s (view p m17) := by
    simp only [mem]
    exact h.saved
  refine ⟨m17,(r15 (r16 (.done _))),⟨⟨l17.stable,fr17,saved⟩,l17.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]


theorem reasonArgs (e : Boundary c p s)
    (h : At c p s t (c.base+76)) :
    ∃ u, Segment c.base c.caller t (reasonArgsEvents c) u ∧ At c p s u (c.base+88) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some ((c.a.input + 8)) ∧
      u.regs.get? .x11 = some (c.frame+40) := by
  let m19 := t
  have l19 : Live c p s m19 19 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p19_2 : m19.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m19,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok19 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value19 : loadWord p m19 (c.frame+56) = c.a.input := by
    rw [readView]
    simp only [m19,kept_view,store_view e]
    exact h.saved.input
  let m20 := advanceRegister c.base 19 m19 .x10 (c.a.input)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 10) 56 .x10 id rfl ok19 (e.readAligned _ _ ok19) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p19_2)) value19 put10 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.frame+56,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p19_2]; rfl
  have p20_10 : m20.regs.get? .x10 = some (c.a.input) := by
    simp (disch := decide) only [m20,m19,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex20 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 20 m20) _ (.Regidx 10) (.Regidx 10) .ADDI (c.a.input) 8
    (reg10 _ _ ((prepare_read (by decide)).trans p20_10)) (put10 _ _)
  let m21 := advanceRegister c.base 20 m20 .x10 ((c.a.input + 8))
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x10 ((c.a.input + 8)) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have p21_2 : m21.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex21 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 21 m21) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 40
    (read_x2 _ _ ((prepare_read (by decide)).trans p21_2)) (put11 _ _)
  let m22 := advanceRegister c.base 21 m21 .x11 (c.frame+40)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x11 (c.frame+40) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have fr20 : Same c p s m20 := Same.advance h.frame c.base 19 .x10 (c.a.input)
  have fr21 : Same c p s m21 := Same.advance fr20 c.base 20 .x10 ((c.a.input + 8))
  have fr22 : Same c p s m22 := Same.advance fr21 c.base 21 .x11 (c.frame+40)
  have mem : view p m22 = (view p t) := by
    simp only [m22,m21,m20,m19,kept_view,store_view e]
  have saved : Slots c s (view p m22) := by
    simp only [mem]
    exact h.saved
  refine ⟨m22,(r19 (r20 (r21 (.done _)))),⟨⟨l22.stable,fr22,saved⟩,l22.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m22,m21,m20,m19,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem teardownArgs (e : Boundary c p s)
    (h : At c p s t (c.base+92)) :
    ∃ u, Segment c.base c.caller t (teardownArgsEvents c) u ∧ At c p s u (c.base+108) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+40) ∧
      u.regs.get? .x12 = some (c.a.actions) ∧
      u.regs.get? .x13 = some (c.a.now) := by
  let m23 := t
  have l23 : Live c p s m23 23 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p23_2 : m23.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok23 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value23 : loadWord p m23 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m23,kept_view,store_view e]
    exact h.saved.state
  let m24 := advanceRegister c.base 23 m23 .x10 (c.a.state)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok23 (e.readAligned _ _ ok23) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p23_2)) value23 put10 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (c.frame+16,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p23_2]; rfl
  have p24_2 : m24.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex24 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 24 m24) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 40
    (read_x2 _ _ ((prepare_read (by decide)).trans p24_2)) (put11 _ _)
  let m25 := advanceRegister c.base 24 m24 .x11 (c.frame+40)
  obtain ⟨h24,l25⟩ := l24.writeReg (j:=25) e .x11 (c.frame+40) rfl (by decide) rfl ex24
  have r24 : Recorded c (event c.base 24) m24 m25 := h24.recorded rfl
  have p25_2 : m25.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m25,m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok25 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value25 : loadWord p m25 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m25,m24,m23,kept_view,store_view e]
    exact h.saved.actions
  let m26 := advanceRegister c.base 25 m25 .x12 (c.a.actions)
  obtain ⟨h25,l26⟩ := l25.load (j:=26) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok25 (e.readAligned _ _ ok25) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p25_2)) value25 put12 rfl (by decide) rfl
  have r25 : Recorded c (event c.base 25 (some (c.frame+24,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p25_2]; rfl
  have p26_2 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,m25,m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok26 : c.access (c.frame+32) 8 := ⟨rfl,(.inl ⟨32,by decide,by decide,by decide,rfl⟩)⟩
  have value26 : loadWord p m26 (c.frame+32) = c.a.now := by
    rw [readView]
    simp only [m26,m25,m24,m23,kept_view,store_view e]
    exact h.saved.time
  let m27 := advanceRegister c.base 26 m26 .x13 (c.a.now)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.now) e
    (.Regidx 2) (.Regidx 13) 32 .x13 id rfl ok26 (e.readAligned _ _ ok26) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p26_2)) value26 put13 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+32,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p26_2]; rfl
  have fr24 : Same c p s m24 := Same.advance h.frame c.base 23 .x10 (c.a.state)
  have fr25 : Same c p s m25 := Same.advance fr24 c.base 24 .x11 (c.frame+40)
  have fr26 : Same c p s m26 := Same.advance fr25 c.base 25 .x12 (c.a.actions)
  have fr27 : Same c p s m27 := Same.advance fr26 c.base 26 .x13 (c.a.now)
  have mem : view p m27 = (view p t) := by
    simp only [m27,m26,m25,m24,m23,kept_view,store_view e]
  have saved : Slots c s (view p m27) := by
    simp only [mem]
    exact h.saved
  refine ⟨m27,(r23 (r24 (r25 (r26 (.done _))))),⟨⟨l27.stable,fr27,saved⟩,l27.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m27,m26,m25,m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem releaseArgs (e : Boundary c p s)
    (h : At c p s t (c.base+112)) :
    ∃ u, Segment c.base c.caller t (releaseArgsEvents c) u ∧ At c p s u (c.base+120) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+48) := by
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
  have ex29 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 29 m29) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 48
    (read_x2 _ _ ((prepare_read (by decide)).trans p29_2)) (put11 _ _)
  let m30 := advanceRegister c.base 29 m29 .x11 (c.frame+48)
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x11 (c.frame+48) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have fr29 : Same c p s m29 := Same.advance h.frame c.base 28 .x10 (c.a.state)
  have fr30 : Same c p s m30 := Same.advance fr29 c.base 29 .x11 (c.frame+48)
  have mem : view p m30 = (view p t) := by
    simp only [m30,m29,m28,kept_view,store_view e]
  have saved : Slots c s (view p m30) := by
    simp only [mem]
    exact h.saved
  refine ⟨m30,(r28 (r29 (.done _))),⟨⟨l30.stable,fr30,saved⟩,l30.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m30,m29,m28,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.QDialFailed.RISCV64
