import Models.RpcPartialRISCV64Events
import Proofs.RpcPartialRISCV64Scratch
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem emptyFields (e : Boundary c p s)
    (h : At c p s t (c.base+104)) :
    ∃ u, Segment c.base c.caller t (emptyFieldsEvents c) u ∧ At c p s u (c.base+144) ∧
      (view p u) = ((((((((((view p t).write64 (c.frame+72) ((0#64))).write64 (c.frame+80) ((0#64))).write64 (c.frame+88) ((0#64))).write64 (c.frame+96) ((0#64))).write64 (c.frame+104) ((0#64))).write64 (c.frame+112) ((0#64))).write64 (c.frame+120) ((0#64))).write64 (c.frame+128) ((0#64))).write64 (c.frame+136) ((0#64))) := by
  let m26 := t
  have l26 : Live c p s m26 26 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex26 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 26 m26) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same26 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same26] at ex26
  let m27 := advanceRegister c.base 26 m26 .x16 ((0#64))
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x16 ((0#64)) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have p27_2 : m27.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p27_16 : m27.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok27 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m28 := storeAdvanced p c.base 27 m27 (c.frame+72) ((0#64))
  obtain ⟨h27,l28⟩ := l27.store (j:=28) (ptr:=c.frame) (a:=c.frame+72) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 72 rfl ok27 (e.writeAligned _ ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p27_2)) (reg16 _ _ ((prepare_read (by decide)).trans p27_16)) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+72,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p27_2]; rfl
  have p28_2 : m28.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p28_16 : m28.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok28 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,by decide,rfl⟩)
  let m29 := storeAdvanced p c.base 28 m28 (c.frame+80) ((0#64))
  obtain ⟨h28,l29⟩ := l28.store (j:=29) (ptr:=c.frame) (a:=c.frame+80) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 80 rfl ok28 (e.writeAligned _ ok28) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p28_2)) (reg16 _ _ ((prepare_read (by decide)).trans p28_16)) rfl
  have r28 : Recorded c (event c.base 28 (some (c.frame+80,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p28_2]; rfl
  have p29_2 : m29.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p29_16 : m29.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok29 : c.writable (c.frame+88) := (.inl ⟨88,by decide,by decide,by decide,rfl⟩)
  let m30 := storeAdvanced p c.base 29 m29 (c.frame+88) ((0#64))
  obtain ⟨h29,l30⟩ := l29.store (j:=30) (ptr:=c.frame) (a:=c.frame+88) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 88 rfl ok29 (e.writeAligned _ ok29) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p29_2)) (reg16 _ _ ((prepare_read (by decide)).trans p29_16)) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+88,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p29_2]; rfl
  have p30_2 : m30.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p30_16 : m30.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok30 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,by decide,rfl⟩)
  let m31 := storeAdvanced p c.base 30 m30 (c.frame+96) ((0#64))
  obtain ⟨h30,l31⟩ := l30.store (j:=31) (ptr:=c.frame) (a:=c.frame+96) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 96 rfl ok30 (e.writeAligned _ ok30) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p30_2)) (reg16 _ _ ((prepare_read (by decide)).trans p30_16)) rfl
  have r30 : Recorded c (event c.base 30 (some (c.frame+96,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p30_2]; rfl
  have p31_2 : m31.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p31_16 : m31.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok31 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,by decide,rfl⟩)
  let m32 := storeAdvanced p c.base 31 m31 (c.frame+104) ((0#64))
  obtain ⟨h31,l32⟩ := l31.store (j:=32) (ptr:=c.frame) (a:=c.frame+104) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 104 rfl ok31 (e.writeAligned _ ok31) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p31_2)) (reg16 _ _ ((prepare_read (by decide)).trans p31_16)) rfl
  have r31 : Recorded c (event c.base 31 (some (c.frame+104,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p31_2]; rfl
  have p32_2 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p32_16 : m32.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok32 : c.writable (c.frame+112) := (.inl ⟨112,by decide,by decide,by decide,rfl⟩)
  let m33 := storeAdvanced p c.base 32 m32 (c.frame+112) ((0#64))
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (ptr:=c.frame) (a:=c.frame+112) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 112 rfl ok32 (e.writeAligned _ ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p32_2)) (reg16 _ _ ((prepare_read (by decide)).trans p32_16)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+112,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p32_2]; rfl
  have p33_2 : m33.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p33_16 : m33.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok33 : c.writable (c.frame+120) := (.inl ⟨120,by decide,by decide,by decide,rfl⟩)
  let m34 := storeAdvanced p c.base 33 m33 (c.frame+120) ((0#64))
  obtain ⟨h33,l34⟩ := l33.store (j:=34) (ptr:=c.frame) (a:=c.frame+120) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 120 rfl ok33 (e.writeAligned _ ok33) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p33_2)) (reg16 _ _ ((prepare_read (by decide)).trans p33_16)) rfl
  have r33 : Recorded c (event c.base 33 (some (c.frame+120,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p33_2]; rfl
  have p34_2 : m34.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p34_16 : m34.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok34 : c.writable (c.frame+128) := (.inl ⟨128,by decide,by decide,by decide,rfl⟩)
  let m35 := storeAdvanced p c.base 34 m34 (c.frame+128) ((0#64))
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (ptr:=c.frame) (a:=c.frame+128) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 128 rfl ok34 (e.writeAligned _ ok34) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p34_2)) (reg16 _ _ ((prepare_read (by decide)).trans p34_16)) rfl
  have r34 : Recorded c (event c.base 34 (some (c.frame+128,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p34_2]; rfl
  have p35_2 : m35.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p35_16 : m35.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok35 : c.writable (c.frame+136) := (.inl ⟨136,by decide,by decide,by decide,rfl⟩)
  let m36 := storeAdvanced p c.base 35 m35 (c.frame+136) ((0#64))
  obtain ⟨h35,l36⟩ := l35.store (j:=36) (ptr:=c.frame) (a:=c.frame+136) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 136 rfl ok35 (e.writeAligned _ ok35) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p35_2)) (reg16 _ _ ((prepare_read (by decide)).trans p35_16)) rfl
  have r35 : Recorded c (event c.base 35 (some (c.frame+136,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x2).map fun a => (a+136#64,8)) = _
    rw [p35_2]; rfl
  have fr27 : Same c p s m27 := Same.advance h.frame c.base 26 .x16 ((0#64))
  have fr28 : Same c p s m28 := store_frame e fr27 ok27
  have fr29 : Same c p s m29 := store_frame e fr28 ok28
  have fr30 : Same c p s m30 := store_frame e fr29 ok29
  have fr31 : Same c p s m31 := store_frame e fr30 ok30
  have fr32 : Same c p s m32 := store_frame e fr31 ok31
  have fr33 : Same c p s m33 := store_frame e fr32 ok32
  have fr34 : Same c p s m34 := store_frame e fr33 ok33
  have fr35 : Same c p s m35 := store_frame e fr34 ok34
  have fr36 : Same c p s m36 := store_frame e fr35 ok35
  have mem : view p m36 = ((((((((((view p t).write64 (c.frame+72) ((0#64))).write64 (c.frame+80) ((0#64))).write64 (c.frame+88) ((0#64))).write64 (c.frame+96) ((0#64))).write64 (c.frame+104) ((0#64))).write64 (c.frame+112) ((0#64))).write64 (c.frame+120) ((0#64))).write64 (c.frame+128) ((0#64))).write64 (c.frame+136) ((0#64))) := by
    simp only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,kept_view,store_view e]
  have saved : Slots c s (view p m36) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) ((0#64))) 80 (by decide) (by decide) (by decide) ((0#64))) 88 (by decide) (by decide) (by decide) ((0#64))) 96 (by decide) (by decide) (by decide) ((0#64))) 104 (by decide) (by decide) (by decide) ((0#64))) 112 (by decide) (by decide) (by decide) ((0#64))) 120 (by decide) (by decide) (by decide) ((0#64))) 128 (by decide) (by decide) (by decide) ((0#64))) 136 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨m36,(r26 (r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (.done _))))))))))),⟨⟨l36.stable,fr36,saved⟩,l36.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem fieldArgs (e : Boundary c p s)
    (h : At c p s t (c.base+144))
    (val36 : (view p t).read64 (c.frame+56) = x)
    (val41 : (view p t).read64 (c.frame+64) = y) :
    ∃ u, Segment c.base c.caller t (fieldArgsEvents c) u ∧ At c p s u (c.base+180) ∧
      (view p u) = (((view p t).write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) ∧
      u.regs.get? .x10 = some (((c.a.state + x) &&& (-8))) ∧
      u.regs.get? .x11 = some (c.frame+144) := by
  let m36 := t
  have l36 : Live c p s m36 36 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p36_2 : m36.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok36 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value36 : loadWord p m36 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m36,kept_view,store_view e]
    exact h.saved.state
  let m37 := advanceRegister c.base 36 m36 .x10 (c.a.state)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok36 (e.readAligned _ _ ok36) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p36_2)) value36 put10 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+16,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p36_2]; rfl
  have p37_2 : m37.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok37 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value37 : loadWord p m37 (c.frame+56) = x := by
    rw [readView]
    simp only [m37,m36,kept_view,store_view e]
    exact val36
  let m38 := advanceRegister c.base 37 m37 .x14 (x)
  obtain ⟨h37,l38⟩ := l37.load (j:=38) (ptr:=c.frame) (a:=c.frame+56) (word:=x) e
    (.Regidx 2) (.Regidx 14) 56 .x14 id rfl ok37 (e.readAligned _ _ ok37) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p37_2)) value37 put14 rfl (by decide) rfl
  have r37 : Recorded c (event c.base 37 (some (c.frame+56,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p37_2]; rfl
  have p38_10 : m38.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p38_14 : m38.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex38 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 38 m38) _ (.Regidx 10) (.Regidx 14) (.Regidx 10) .ADD (c.a.state) (x)
    (reg10 _ _ ((prepare_read (by decide)).trans p38_10)) (reg14 _ _ ((prepare_read (by decide)).trans p38_14)) (put10 _ _)
  let m39 := advanceRegister c.base 38 m38 .x10 ((c.a.state + x))
  obtain ⟨h38,l39⟩ := l38.writeReg (j:=39) e .x10 ((c.a.state + x)) rfl (by decide) rfl ex38
  have r38 : Recorded c (event c.base 38) m38 m39 := h38.recorded rfl
  have p39_10 : m39.regs.get? .x10 = some ((c.a.state + x)) := by
    simp (disch := decide) only [m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex39 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 39 m39) _ (.Regidx 10) (.Regidx 10) .ANDI ((c.a.state + x)) 4088
    (reg10 _ _ ((prepare_read (by decide)).trans p39_10)) (put10 _ _)
  let m40 := advanceRegister c.base 39 m39 .x10 (((c.a.state + x) &&& (-8)))
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x10 (((c.a.state + x) &&& (-8))) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have p40_14 : m40.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m40,m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex40 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 40 m40) _ (.Regidx 14) (.Regidx 14) .ANDI (x) 7
    (reg14 _ _ ((prepare_read (by decide)).trans p40_14)) (put14 _ _)
  let m41 := advanceRegister c.base 40 m40 .x14 ((x &&& 7))
  obtain ⟨h40,l41⟩ := l40.writeReg (j:=41) e .x14 ((x &&& 7)) rfl (by decide) rfl ex40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  have p41_2 : m41.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p41_14 : m41.regs.get? .x14 = some ((x &&& 7)) := by
    simp (disch := decide) only [m41,m40,m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok41 : c.writable (c.frame+144) := (.inl ⟨144,by decide,by decide,by decide,rfl⟩)
  let m42 := storeAdvanced p c.base 41 m41 (c.frame+144) ((x &&& 7))
  obtain ⟨h41,l42⟩ := l41.store (j:=42) (ptr:=c.frame) (a:=c.frame+144) (word:=(x &&& 7)) e
    (.Regidx 14) (.Regidx 2) 144 rfl ok41 (e.writeAligned _ ok41) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p41_2)) (reg14 _ _ ((prepare_read (by decide)).trans p41_14)) rfl
  have r41 : Recorded c (event c.base 41 (some (c.frame+144,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x2).map fun a => (a+144#64,8)) = _
    rw [p41_2]; rfl
  have p42_2 : m42.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok42 : c.access (c.frame+64) 8 := ⟨rfl,(.inl ⟨64,by decide,by decide,by decide,rfl⟩)⟩
  have value42 : loadWord p m42 (c.frame+64) = y := by
    rw [readView]
    simp only [m42,m41,m40,m39,m38,m37,m36,kept_view,store_view e]
    rw [savedWord e _ (c.frame+144) (c.frame+64) _ ⟨144,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val41
  let m43 := advanceRegister c.base 42 m42 .x15 (y)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=c.frame) (a:=c.frame+64) (word:=y) e
    (.Regidx 2) (.Regidx 15) 64 .x15 id rfl ok42 (e.readAligned _ _ ok42) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p42_2)) value42 put15 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.frame+64,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p42_2]; rfl
  have p43_2 : m43.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p43_15 : m43.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok43 : c.writable (c.frame+152) := (.inl ⟨152,by decide,by decide,by decide,rfl⟩)
  let m44 := storeAdvanced p c.base 43 m43 (c.frame+152) (y)
  obtain ⟨h43,l44⟩ := l43.store (j:=44) (ptr:=c.frame) (a:=c.frame+152) (word:=y) e
    (.Regidx 15) (.Regidx 2) 152 rfl ok43 (e.writeAligned _ ok43) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p43_2)) (reg15 _ _ ((prepare_read (by decide)).trans p43_15)) rfl
  have r43 : Recorded c (event c.base 43 (some (c.frame+152,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x2).map fun a => (a+152#64,8)) = _
    rw [p43_2]; rfl
  have p44_2 : m44.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex44 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 44 m44) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 144
    (read_x2 _ _ ((prepare_read (by decide)).trans p44_2)) (put11 _ _)
  let m45 := advanceRegister c.base 44 m44 .x11 (c.frame+144)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x11 (c.frame+144) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have fr37 : Same c p s m37 := Same.advance h.frame c.base 36 .x10 (c.a.state)
  have fr38 : Same c p s m38 := Same.advance fr37 c.base 37 .x14 (x)
  have fr39 : Same c p s m39 := Same.advance fr38 c.base 38 .x10 ((c.a.state + x))
  have fr40 : Same c p s m40 := Same.advance fr39 c.base 39 .x10 (((c.a.state + x) &&& (-8)))
  have fr41 : Same c p s m41 := Same.advance fr40 c.base 40 .x14 ((x &&& 7))
  have fr42 : Same c p s m42 := store_frame e fr41 ok41
  have fr43 : Same c p s m43 := Same.advance fr42 c.base 42 .x15 (y)
  have fr44 : Same c p s m44 := store_frame e fr43 ok43
  have fr45 : Same c p s m45 := Same.advance fr44 c.base 44 .x11 (c.frame+144)
  have mem : view p m45 = (((view p t).write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) := by
    simp only [m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,kept_view,store_view e]
  have saved : Slots c s (view p m45) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 144 (by decide) (by decide) (by decide) ((x &&& 7))) 152 (by decide) (by decide) (by decide) (y))
  refine ⟨m45,(r36 (r37 (r38 (r39 (r40 (r41 (r42 (r43 (r44 (.done _)))))))))),⟨⟨l45.stable,fr45,saved⟩,l45.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m45,m44,m43,m42,m41,m40,m39,m38,m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem fieldStatus (e : Boundary c p s)
    (h : At c p s t (c.base+184))
    (val45 : (view p t).read64 (c.frame+144) = x) :
    ∃ u, Segment c.base c.caller t (fieldStatusEvents c) u ∧ At c p s u (c.base+188) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) := by
  let m46 := t
  have l46 : Live c p s m46 46 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p46_2 : m46.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m46,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok46 : c.access (c.frame+144) 8 := ⟨rfl,(.inl ⟨144,by decide,by decide,by decide,rfl⟩)⟩
  have value46 : loadWord p m46 (c.frame+144) = x := by
    rw [readView]
    simp only [m46,kept_view,store_view e]
    exact val45
  let m47 := advanceRegister c.base 46 m46 .x14 (x)
  obtain ⟨h46,l47⟩ := l46.load (j:=47) (ptr:=c.frame) (a:=c.frame+144) (word:=x) e
    (.Regidx 2) (.Regidx 14) 144 .x14 id rfl ok46 (e.readAligned _ _ ok46) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p46_2)) value46 put14 rfl (by decide) rfl
  have r46 : Recorded c (event c.base 46 (some (c.frame+144,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x2).map fun a => (a+144#64,8)) = _
    rw [p46_2]; rfl
  have fr47 : Same c p s m47 := Same.advance h.frame c.base 46 .x14 (x)
  have mem : view p m47 = (view p t) := by
    simp only [m47,m46,kept_view,store_view e]
  have saved : Slots c s (view p m47) := by
    simp only [mem]
    exact h.saved
  refine ⟨m47,(r46 (.done _)),⟨⟨l47.stable,fr47,saved⟩,l47.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m47,m46,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcPartial.RISCV64
