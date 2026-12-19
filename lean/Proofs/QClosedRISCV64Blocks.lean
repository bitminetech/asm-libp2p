import Models.QClosedRISCV64Events
import Proofs.QClosedRISCV64Scratch
noncomputable section

namespace Libp2p.QClosed.RISCV64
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
    (h : At c p s t (c.base+20))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input)) :
    ∃ u, Segment c.base c.caller t (searchArgsEvents c) u ∧ At c p s u (c.base+24) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x12 = some (c.frame+48) := by
  let m5 := t
  have l5 : Live c p s m5 5 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p5_2 : m5.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m5,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex5 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 5 m5) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 48
    (read_x2 _ _ ((prepare_read (by decide)).trans p5_2)) (put12 _ _)
  let m6 := advanceRegister c.base 5 m5 .x12 (c.frame+48)
  obtain ⟨h5,l6⟩ := l5.writeReg (j:=6) e .x12 (c.frame+48) rfl (by decide) rfl ex5
  have r5 : Recorded c (event c.base 5) m5 m6 := h5.recorded rfl
  have fr6 : Same c p s m6 := Same.advance h.frame c.base 5 .x12 (c.frame+48)
  have mem : view p m6 = (view p t) := by
    simp only [m6,m5,kept_view,store_view e]
  have saved : Slots c s (view p m6) := by
    simp only [mem]
    exact h.saved
  refine ⟨m6,(r5 (.done _)),⟨⟨l6.stable,fr6,saved⟩,l6.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m6,m5,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]


theorem loadOffset (e : Boundary c p s)
    (h : At c p s t (c.base+28))
    (val5 : (view p t).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment c.base c.caller t (loadOffsetEvents c) u ∧ At c p s u (c.base+32) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (word (offset c.a.q)) := by
  let m7 := t
  have l7 : Live c p s m7 7 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p7_2 : m7.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m7,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok7 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value7 : loadWord p m7 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m7,kept_view,store_view e]
    exact val5
  let m8 := advanceRegister c.base 7 m7 .x14 (word (offset c.a.q))
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok7 (e.readAligned _ _ ok7) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p7_2)) value7 put14 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.frame+48,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p7_2]; rfl
  have fr8 : Same c p s m8 := Same.advance h.frame c.base 7 .x14 (word (offset c.a.q))
  have mem : view p m8 = (view p t) := by
    simp only [m8,m7,kept_view,store_view e]
  have saved : Slots c s (view p m8) := by
    simp only [mem]
    exact h.saved
  refine ⟨m8,(r7 (.done _)),⟨⟨l8.stable,fr8,saved⟩,l8.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m8,m7,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem connection (e : Boundary c p s)
    (h : At c p s t (c.base+36))
    (in4 : t.regs.get? .x14 = some (word (offset c.a.q))) :
    ∃ u, Segment c.base c.caller t (connectionEvents c) u ∧ At c p s u (c.base+44) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  let m9 := t
  have l9 : Live c p s m9 9 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p9_2 : m9.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m9,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok9 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value9 : loadWord p m9 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m9,kept_view,store_view e]
    exact h.saved.state
  let m10 := advanceRegister c.base 9 m9 .x10 (c.a.state)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok9 (e.readAligned _ _ ok9) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p9_2)) value9 put10 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.frame+16,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p9_2]; rfl
  have p10_14 : m10.regs.get? .x14 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m10,m9,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p10_10 : m10.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m10,m9,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex10 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 10 m10) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (offset c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p10_14)) (reg10 _ _ ((prepare_read (by decide)).trans p10_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex10
  let m11 := advanceRegister c.base 10 m10 .x14 (c.a.connection)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x14 (c.a.connection) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have fr10 : Same c p s m10 := Same.advance h.frame c.base 9 .x10 (c.a.state)
  have fr11 : Same c p s m11 := Same.advance fr10 c.base 10 .x14 (c.a.connection)
  have mem : view p m11 = (view p t) := by
    simp only [m11,m10,m9,kept_view,store_view e]
  have saved : Slots c s (view p m11) := by
    simp only [mem]
    exact h.saved
  refine ⟨m11,(r9 (r10 (.done _))),⟨⟨l11.stable,fr11,saved⟩,l11.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m11,m10,m9,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem header (e : Boundary c p s) (hit : offset c.a.q ≠ 0)
    (h : At c p s t (c.base+44))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val9 : (view p t).read64 (c.a.connection) = x) :
    ∃ u, Segment c.base c.caller t (headerEvents c) u ∧ At c p s u (c.base+52) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x15 = some ((x >>> 32)) := by
  let m11 := t
  have l11 : Live c p s m11 11 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p11_14 : m11.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m11,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ok11 : c.access (c.a.connection) 8 := ⟨rfl,(.inr (.header hit))⟩
  have value11 : loadWord p m11 (c.a.connection) = x := by
    rw [readView]
    simp only [m11,kept_view,store_view e]
    exact val9
  let m12 := advanceRegister c.base 11 m11 .x15 (x)
  obtain ⟨h11,l12⟩ := l11.load (j:=12) (ptr:=c.a.connection) (a:=c.a.connection) (word:=x) e
    (.Regidx 14) (.Regidx 15) 0 .x15 id rfl ok11 (e.readAligned _ _ ok11) (by change c.a.connection + 0#64 = _; simp)
    (reg14 _ _ ((prepare_read (by decide)).trans p11_14)) value11 put15 rfl (by decide) rfl
  have r11 : Recorded c (event c.base 11 (some (c.a.connection,8))) m11 m12 := by
    apply h11.recorded
    change event c.base 11 ((m11.regs.get? .x14).map fun a => (a+0#64,8)) = _
    rw [p11_14]; simp
  have p12_15 : m12.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m12,m11,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex12 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 12 m12) _ (.Regidx 15) (.Regidx 15) .SRLI (x) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p12_15)) (put15 _ _)
  let m13 := advanceRegister c.base 12 m12 .x15 ((x >>> 32))
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x15 ((x >>> 32)) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have fr12 : Same c p s m12 := Same.advance h.frame c.base 11 .x15 (x)
  have fr13 : Same c p s m13 := Same.advance fr12 c.base 12 .x15 ((x >>> 32))
  have mem : view p m13 = (view p t) := by
    simp only [m13,m12,m11,kept_view,store_view e]
  have saved : Slots c s (view p m13) := by
    simp only [mem]
    exact h.saved
  refine ⟨m13,(r11 (r12 (.done _))),⟨⟨l13.stable,fr13,saved⟩,l13.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m13,m12,m11,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]


theorem teardownArgs (e : Boundary c p s)
    (h : At c p s t (c.base+60))
    (in0 : t.regs.get? .x10 = some (c.a.state)) :
    ∃ u, Segment c.base c.caller t (teardownArgsEvents c) u ∧ At c p s u (c.base+80) ∧
      (view p u) = ((view p t).write64 (c.frame+40) ((7#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+40) ∧
      u.regs.get? .x12 = some (c.a.actions) ∧
      u.regs.get? .x13 = some (c.a.now) := by
  let m15 := t
  have l15 : Live c p s m15 15 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex15 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 15 m15) _ (.Regidx 0) (.Regidx 14) .ADDI (0#64) 7
    rfl (put14 _ _)
  let m16 := advanceRegister c.base 15 m15 .x14 ((7#64))
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x14 ((7#64)) rfl (by decide) rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have p16_2 : m16.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have p16_14 : m16.regs.get? .x14 = some ((7#64)) := by
    simp (disch := decide) only [m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok16 : c.writable (c.frame+40) := (.inl ⟨40,by decide,by decide,by decide,rfl⟩)
  let m17 := storeAdvanced p c.base 16 m16 (c.frame+40) ((7#64))
  obtain ⟨h16,l17⟩ := l16.store (j:=17) (ptr:=c.frame) (a:=c.frame+40) (word:=(7#64)) e
    (.Regidx 14) (.Regidx 2) 40 rfl ok16 (e.writeAligned _ ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p16_2)) (reg14 _ _ ((prepare_read (by decide)).trans p16_14)) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+40,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p16_2]; rfl
  have p17_2 : m17.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex17 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 17 m17) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 40
    (read_x2 _ _ ((prepare_read (by decide)).trans p17_2)) (put11 _ _)
  let m18 := advanceRegister c.base 17 m17 .x11 (c.frame+40)
  obtain ⟨h17,l18⟩ := l17.writeReg (j:=18) e .x11 (c.frame+40) rfl (by decide) rfl ex17
  have r17 : Recorded c (event c.base 17) m17 m18 := h17.recorded rfl
  have p18_2 : m18.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m18,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok18 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value18 : loadWord p m18 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m18,m17,m16,m15,kept_view,store_view e]
    rw [savedWord e _ (c.frame+40) (c.frame+24) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.actions
  let m19 := advanceRegister c.base 18 m18 .x12 (c.a.actions)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok18 (e.readAligned _ _ ok18) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p18_2)) value18 put12 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.frame+24,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p18_2]; rfl
  have p19_2 : m19.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok19 : c.access (c.frame+32) 8 := ⟨rfl,(.inl ⟨32,by decide,by decide,by decide,rfl⟩)⟩
  have value19 : loadWord p m19 (c.frame+32) = c.a.now := by
    rw [readView]
    simp only [m19,m18,m17,m16,m15,kept_view,store_view e]
    rw [savedWord e _ (c.frame+40) (c.frame+32) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.time
  let m20 := advanceRegister c.base 19 m19 .x13 (c.a.now)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.now) e
    (.Regidx 2) (.Regidx 13) 32 .x13 id rfl ok19 (e.readAligned _ _ ok19) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p19_2)) value19 put13 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.frame+32,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p19_2]; rfl
  have fr16 : Same c p s m16 := Same.advance h.frame c.base 15 .x14 ((7#64))
  have fr17 : Same c p s m17 := store_frame e fr16 ok16
  have fr18 : Same c p s m18 := Same.advance fr17 c.base 17 .x11 (c.frame+40)
  have fr19 : Same c p s m19 := Same.advance fr18 c.base 18 .x12 (c.a.actions)
  have fr20 : Same c p s m20 := Same.advance fr19 c.base 19 .x13 (c.a.now)
  have mem : view p m20 = ((view p t).write64 (c.frame+40) ((7#64))) := by
    simp only [m20,m19,m18,m17,m16,m15,kept_view,store_view e]
  have saved : Slots c s (view p m20) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 40 (by decide) (by decide) (by decide) ((7#64)))
  refine ⟨m20,(r15 (r16 (r17 (r18 (r19 (.done _)))))),⟨⟨l20.stable,fr20,saved⟩,l20.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m20,m19,m18,m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


theorem releaseArgs (e : Boundary c p s)
    (h : At c p s t (c.base+84)) :
    ∃ u, Segment c.base c.caller t (releaseArgsEvents c) u ∧ At c p s u (c.base+92) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+48) := by
  let m21 := t
  have l21 : Live c p s m21 21 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p21_2 : m21.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok21 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value21 : loadWord p m21 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m21,kept_view,store_view e]
    exact h.saved.state
  let m22 := advanceRegister c.base 21 m21 .x10 (c.a.state)
  obtain ⟨h21,l22⟩ := l21.load (j:=22) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok21 (e.readAligned _ _ ok21) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p21_2)) value21 put10 rfl (by decide) rfl
  have r21 : Recorded c (event c.base 21 (some (c.frame+16,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p21_2]; rfl
  have p22_2 : m22.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex22 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 22 m22) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 48
    (read_x2 _ _ ((prepare_read (by decide)).trans p22_2)) (put11 _ _)
  let m23 := advanceRegister c.base 22 m22 .x11 (c.frame+48)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x11 (c.frame+48) rfl (by decide) rfl ex22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have fr22 : Same c p s m22 := Same.advance h.frame c.base 21 .x10 (c.a.state)
  have fr23 : Same c p s m23 := Same.advance fr22 c.base 22 .x11 (c.frame+48)
  have mem : view p m23 = (view p t) := by
    simp only [m23,m22,m21,kept_view,store_view e]
  have saved : Slots c s (view p m23) := by
    simp only [mem]
    exact h.saved
  refine ⟨m23,(r21 (r22 (.done _))),⟨⟨l23.stable,fr23,saved⟩,l23.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.QClosed.RISCV64
