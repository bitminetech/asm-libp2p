import Models.RpcSubRISCV64Events
import Proofs.RpcSubRISCV64Scratch
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem fieldArgs (e : Boundary c p s)
    (h : At c p s t (c.base+104))
    (val26 : (view p t).read64 (c.frame+56) = x)
    (val31 : (view p t).read64 (c.frame+64) = y) :
    ∃ u, Segment c.base c.caller t (fieldArgsEvents c) u ∧ At c p s u (c.base+140) ∧
      (view p u) = (((view p t).write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) ∧
      u.regs.get? .x10 = some (((c.a.state + x) &&& (-8))) ∧
      u.regs.get? .x11 = some (c.frame+144) := by
  let m26 := t
  have l26 : Live c p s m26 26 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p26_2 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok26 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value26 : loadWord p m26 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m26,kept_view,store_view e]
    exact h.saved.state
  let m27 := advanceRegister c.base 26 m26 .x10 (c.a.state)
  obtain ⟨h26,l27⟩ := l26.load (j:=27) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok26 (e.readAligned _ _ ok26) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p26_2)) value26 put10 rfl (by decide) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+16,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p26_2]; rfl
  have p27_2 : m27.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok27 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value27 : loadWord p m27 (c.frame+56) = x := by
    rw [readView]
    simp only [m27,m26,kept_view,store_view e]
    exact val26
  let m28 := advanceRegister c.base 27 m27 .x14 (x)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.frame) (a:=c.frame+56) (word:=x) e
    (.Regidx 2) (.Regidx 14) 56 .x14 id rfl ok27 (e.readAligned _ _ ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p27_2)) value27 put14 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+56,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p27_2]; rfl
  have p28_10 : m28.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p28_14 : m28.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex28 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 28 m28) _ (.Regidx 10) (.Regidx 14) (.Regidx 10) .ADD (c.a.state) (x)
    (reg10 _ _ ((prepare_read (by decide)).trans p28_10)) (reg14 _ _ ((prepare_read (by decide)).trans p28_14)) (put10 _ _)
  let m29 := advanceRegister c.base 28 m28 .x10 ((c.a.state + x))
  obtain ⟨h28,l29⟩ := l28.writeReg (j:=29) e .x10 ((c.a.state + x)) rfl (by decide) rfl ex28
  have r28 : Recorded c (event c.base 28) m28 m29 := h28.recorded rfl
  have p29_10 : m29.regs.get? .x10 = some ((c.a.state + x)) := by
    simp (disch := decide) only [m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex29 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 29 m29) _ (.Regidx 10) (.Regidx 10) .ANDI ((c.a.state + x)) 4088
    (reg10 _ _ ((prepare_read (by decide)).trans p29_10)) (put10 _ _)
  let m30 := advanceRegister c.base 29 m29 .x10 (((c.a.state + x) &&& (-8)))
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x10 (((c.a.state + x) &&& (-8))) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have p30_14 : m30.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex30 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 30 m30) _ (.Regidx 14) (.Regidx 14) .ANDI (x) 7
    (reg14 _ _ ((prepare_read (by decide)).trans p30_14)) (put14 _ _)
  let m31 := advanceRegister c.base 30 m30 .x14 ((x &&& 7))
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x14 ((x &&& 7)) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have p31_2 : m31.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p31_14 : m31.regs.get? .x14 = some ((x &&& 7)) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok31 : c.writable (c.frame+144) := (.inl ⟨144,by decide,by decide,by decide,rfl⟩)
  let m32 := storeAdvanced p c.base 31 m31 (c.frame+144) ((x &&& 7))
  obtain ⟨h31,l32⟩ := l31.store (j:=32) (ptr:=c.frame) (a:=c.frame+144) (word:=(x &&& 7)) e
    (.Regidx 14) (.Regidx 2) 144 rfl ok31 (e.writeAligned _ ok31) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p31_2)) (reg14 _ _ ((prepare_read (by decide)).trans p31_14)) rfl
  have r31 : Recorded c (event c.base 31 (some (c.frame+144,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x2).map fun a => (a+144#64,8)) = _
    rw [p31_2]; rfl
  have p32_2 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok32 : c.access (c.frame+64) 8 := ⟨rfl,(.inl ⟨64,by decide,by decide,by decide,rfl⟩)⟩
  have value32 : loadWord p m32 (c.frame+64) = y := by
    rw [readView]
    simp only [m32,m31,m30,m29,m28,m27,m26,kept_view,store_view e]
    rw [savedWord e _ (c.frame+144) (c.frame+64) _ ⟨144,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val31
  let m33 := advanceRegister c.base 32 m32 .x15 (y)
  obtain ⟨h32,l33⟩ := l32.load (j:=33) (ptr:=c.frame) (a:=c.frame+64) (word:=y) e
    (.Regidx 2) (.Regidx 15) 64 .x15 id rfl ok32 (e.readAligned _ _ ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p32_2)) value32 put15 rfl (by decide) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+64,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p32_2]; rfl
  have p33_2 : m33.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p33_15 : m33.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok33 : c.writable (c.frame+152) := (.inl ⟨152,by decide,by decide,by decide,rfl⟩)
  let m34 := storeAdvanced p c.base 33 m33 (c.frame+152) (y)
  obtain ⟨h33,l34⟩ := l33.store (j:=34) (ptr:=c.frame) (a:=c.frame+152) (word:=y) e
    (.Regidx 15) (.Regidx 2) 152 rfl ok33 (e.writeAligned _ ok33) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p33_2)) (reg15 _ _ ((prepare_read (by decide)).trans p33_15)) rfl
  have r33 : Recorded c (event c.base 33 (some (c.frame+152,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x2).map fun a => (a+152#64,8)) = _
    rw [p33_2]; rfl
  have p34_2 : m34.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex34 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 34 m34) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 144
    (read_x2 _ _ ((prepare_read (by decide)).trans p34_2)) (put11 _ _)
  let m35 := advanceRegister c.base 34 m34 .x11 (c.frame+144)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x11 (c.frame+144) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have fr27 : Same c p s m27 := Same.advance h.frame c.base 26 .x10 (c.a.state)
  have fr28 : Same c p s m28 := Same.advance fr27 c.base 27 .x14 (x)
  have fr29 : Same c p s m29 := Same.advance fr28 c.base 28 .x10 ((c.a.state + x))
  have fr30 : Same c p s m30 := Same.advance fr29 c.base 29 .x10 (((c.a.state + x) &&& (-8)))
  have fr31 : Same c p s m31 := Same.advance fr30 c.base 30 .x14 ((x &&& 7))
  have fr32 : Same c p s m32 := store_frame e fr31 ok31
  have fr33 : Same c p s m33 := Same.advance fr32 c.base 32 .x15 (y)
  have fr34 : Same c p s m34 := store_frame e fr33 ok33
  have fr35 : Same c p s m35 := Same.advance fr34 c.base 34 .x11 (c.frame+144)
  have mem : view p m35 = (((view p t).write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) := by
    simp only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,kept_view,store_view e]
  have saved : Slots c s (view p m35) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 144 (by decide) (by decide) (by decide) ((x &&& 7))) 152 (by decide) (by decide) (by decide) (y))
  refine ⟨m35,(r26 (r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (.done _)))))))))),⟨⟨l35.stable,fr35,saved⟩,l35.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,m26,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem fieldStatus (e : Boundary c p s)
    (h : At c p s t (c.base+144))
    (val35 : (view p t).read64 (c.frame+144) = x) :
    ∃ u, Segment c.base c.caller t (fieldStatusEvents c) u ∧ At c p s u (c.base+148) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) := by
  let m36 := t
  have l36 : Live c p s m36 36 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p36_2 : m36.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok36 : c.access (c.frame+144) 8 := ⟨rfl,(.inl ⟨144,by decide,by decide,by decide,rfl⟩)⟩
  have value36 : loadWord p m36 (c.frame+144) = x := by
    rw [readView]
    simp only [m36,kept_view,store_view e]
    exact val35
  let m37 := advanceRegister c.base 36 m36 .x14 (x)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=c.frame) (a:=c.frame+144) (word:=x) e
    (.Regidx 2) (.Regidx 14) 144 .x14 id rfl ok36 (e.readAligned _ _ ok36) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p36_2)) value36 put14 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+144,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map fun a => (a+144#64,8)) = _
    rw [p36_2]; rfl
  have fr37 : Same c p s m37 := Same.advance h.frame c.base 36 .x14 (x)
  have mem : view p m37 = (view p t) := by
    simp only [m37,m36,kept_view,store_view e]
  have saved : Slots c s (view p m37) := by
    simp only [mem]
    exact h.saved
  refine ⟨m37,(r36 (.done _)),⟨⟨l37.stable,fr37,saved⟩,l37.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m37,m36,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem advanceField (e : Boundary c p s)
    (h : At c p s t (c.base+160))
    (val38 : (view p t).read64 (c.frame+56) = x)
    (val39 : (view p t).read64 (c.frame+64) = y)
    (val40 : (view p t).read64 (c.frame+184) = v) :
    ∃ u, Segment c.base c.caller t (advanceFieldEvents c) u ∧ At c p s u (c.base+188) ∧
      (view p u) = (((view p t).write64 (c.frame+64) ((y - v))).write64 (c.frame+56) ((v + x))) ∧
      u.regs.get? .x14 = some (x) := by
  let m40 := t
  have l40 : Live c p s m40 40 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p40_2 : m40.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok40 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value40 : loadWord p m40 (c.frame+56) = x := by
    rw [readView]
    simp only [m40,kept_view,store_view e]
    exact val38
  let m41 := advanceRegister c.base 40 m40 .x14 (x)
  obtain ⟨h40,l41⟩ := l40.load (j:=41) (ptr:=c.frame) (a:=c.frame+56) (word:=x) e
    (.Regidx 2) (.Regidx 14) 56 .x14 id rfl ok40 (e.readAligned _ _ ok40) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p40_2)) value40 put14 rfl (by decide) rfl
  have r40 : Recorded c (event c.base 40 (some (c.frame+56,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p40_2]; rfl
  have p41_2 : m41.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m41,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok41 : c.access (c.frame+64) 8 := ⟨rfl,(.inl ⟨64,by decide,by decide,by decide,rfl⟩)⟩
  have value41 : loadWord p m41 (c.frame+64) = y := by
    rw [readView]
    simp only [m41,m40,kept_view,store_view e]
    exact val39
  let m42 := advanceRegister c.base 41 m41 .x15 (y)
  obtain ⟨h41,l42⟩ := l41.load (j:=42) (ptr:=c.frame) (a:=c.frame+64) (word:=y) e
    (.Regidx 2) (.Regidx 15) 64 .x15 id rfl ok41 (e.readAligned _ _ ok41) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p41_2)) value41 put15 rfl (by decide) rfl
  have r41 : Recorded c (event c.base 41 (some (c.frame+64,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p41_2]; rfl
  have p42_2 : m42.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m42,m41,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok42 : c.access (c.frame+184) 8 := ⟨rfl,(.inl ⟨184,by decide,by decide,by decide,rfl⟩)⟩
  have value42 : loadWord p m42 (c.frame+184) = v := by
    rw [readView]
    simp only [m42,m41,m40,kept_view,store_view e]
    exact val40
  let m43 := advanceRegister c.base 42 m42 .x16 (v)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=c.frame) (a:=c.frame+184) (word:=v) e
    (.Regidx 2) (.Regidx 16) 184 .x16 id rfl ok42 (e.readAligned _ _ ok42) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p42_2)) value42 put16 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.frame+184,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x2).map fun a => (a+184#64,8)) = _
    rw [p42_2]; rfl
  have p43_15 : m43.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m43,m42,m41,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p43_16 : m43.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m43,m42,m41,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex43 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 43 m43) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .SUB (y) (v)
    (reg15 _ _ ((prepare_read (by decide)).trans p43_15)) (reg16 _ _ ((prepare_read (by decide)).trans p43_16)) (put15 _ _)
  let m44 := advanceRegister c.base 43 m43 .x15 ((y - v))
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x15 ((y - v)) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have p44_2 : m44.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p44_15 : m44.regs.get? .x15 = some ((y - v)) := by
    simp (disch := decide) only [m44,m43,m42,m41,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok44 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m45 := storeAdvanced p c.base 44 m44 (c.frame+64) ((y - v))
  obtain ⟨h44,l45⟩ := l44.store (j:=45) (ptr:=c.frame) (a:=c.frame+64) (word:=(y - v)) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok44 (e.writeAligned _ ok44) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p44_2)) (reg15 _ _ ((prepare_read (by decide)).trans p44_15)) rfl
  have r44 : Recorded c (event c.base 44 (some (c.frame+64,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p44_2]; rfl
  have p45_16 : m45.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p45_14 : m45.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex45 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 45 m45) _ (.Regidx 16) (.Regidx 14) (.Regidx 16) .ADD (v) (x)
    (reg16 _ _ ((prepare_read (by decide)).trans p45_16)) (reg14 _ _ ((prepare_read (by decide)).trans p45_14)) (put16 _ _)
  let m46 := advanceRegister c.base 45 m45 .x16 ((v + x))
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x16 ((v + x)) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have p46_2 : m46.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p46_16 : m46.regs.get? .x16 = some ((v + x)) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok46 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,by decide,rfl⟩)
  let m47 := storeAdvanced p c.base 46 m46 (c.frame+56) ((v + x))
  obtain ⟨h46,l47⟩ := l46.store (j:=47) (ptr:=c.frame) (a:=c.frame+56) (word:=(v + x)) e
    (.Regidx 16) (.Regidx 2) 56 rfl ok46 (e.writeAligned _ ok46) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p46_2)) (reg16 _ _ ((prepare_read (by decide)).trans p46_16)) rfl
  have r46 : Recorded c (event c.base 46 (some (c.frame+56,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p46_2]; rfl
  have fr41 : Same c p s m41 := Same.advance h.frame c.base 40 .x14 (x)
  have fr42 : Same c p s m42 := Same.advance fr41 c.base 41 .x15 (y)
  have fr43 : Same c p s m43 := Same.advance fr42 c.base 42 .x16 (v)
  have fr44 : Same c p s m44 := Same.advance fr43 c.base 43 .x15 ((y - v))
  have fr45 : Same c p s m45 := store_frame e fr44 ok44
  have fr46 : Same c p s m46 := Same.advance fr45 c.base 45 .x16 ((v + x))
  have fr47 : Same c p s m47 := store_frame e fr46 ok46
  have mem : view p m47 = (((view p t).write64 (c.frame+64) ((y - v))).write64 (c.frame+56) ((v + x))) := by
    simp only [m47,m46,m45,m44,m43,m42,m41,m40,kept_view,store_view e]
  have saved : Slots c s (view p m47) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) ((y - v))) 56 (by decide) (by decide) (by decide) ((v + x)))
  refine ⟨m47,(r40 (r41 (r42 (r43 (r44 (r45 (r46 (.done _)))))))),⟨⟨l47.stable,fr47,saved⟩,l47.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,m40,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem fieldData (e : Boundary c p s) (key wire value : Word)
    (h : At c p s t (c.base+188))
    (in4 : t.regs.get? .x14 = some (x))
    (val45 : (view p t).read64 (c.frame+152) = key)
    (val46 : (view p t).read64 (c.frame+160) = wire)
    (val47 : (view p t).read64 (c.frame+168) = value) :
    ∃ u, Segment c.base c.caller t (fieldDataEvents c) u ∧ At c p s u (c.base+200) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some (key) ∧
      u.regs.get? .x16 = some (wire) ∧
      u.regs.get? .x17 = some (value) := by
  let m47 := t
  have l47 : Live c p s m47 47 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p47_2 : m47.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok47 : c.access (c.frame+152) 8 := ⟨rfl,(.inl ⟨152,by decide,by decide,by decide,rfl⟩)⟩
  have value47 : loadWord p m47 (c.frame+152) = key := by
    rw [readView]
    simp only [m47,kept_view,store_view e]
    exact val45
  let m48 := advanceRegister c.base 47 m47 .x15 (key)
  obtain ⟨h47,l48⟩ := l47.load (j:=48) (ptr:=c.frame) (a:=c.frame+152) (word:=key) e
    (.Regidx 2) (.Regidx 15) 152 .x15 id rfl ok47 (e.readAligned _ _ ok47) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p47_2)) value47 put15 rfl (by decide) rfl
  have r47 : Recorded c (event c.base 47 (some (c.frame+152,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x2).map fun a => (a+152#64,8)) = _
    rw [p47_2]; rfl
  have p48_2 : m48.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m48,m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok48 : c.access (c.frame+160) 8 := ⟨rfl,(.inl ⟨160,by decide,by decide,by decide,rfl⟩)⟩
  have value48 : loadWord p m48 (c.frame+160) = wire := by
    rw [readView]
    simp only [m48,m47,kept_view,store_view e]
    exact val46
  let m49 := advanceRegister c.base 48 m48 .x16 (wire)
  obtain ⟨h48,l49⟩ := l48.load (j:=49) (ptr:=c.frame) (a:=c.frame+160) (word:=wire) e
    (.Regidx 2) (.Regidx 16) 160 .x16 id rfl ok48 (e.readAligned _ _ ok48) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p48_2)) value48 put16 rfl (by decide) rfl
  have r48 : Recorded c (event c.base 48 (some (c.frame+160,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x2).map fun a => (a+160#64,8)) = _
    rw [p48_2]; rfl
  have p49_2 : m49.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok49 : c.access (c.frame+168) 8 := ⟨rfl,(.inl ⟨168,by decide,by decide,by decide,rfl⟩)⟩
  have value49 : loadWord p m49 (c.frame+168) = value := by
    rw [readView]
    simp only [m49,m48,m47,kept_view,store_view e]
    exact val47
  let m50 := advanceRegister c.base 49 m49 .x17 (value)
  obtain ⟨h49,l50⟩ := l49.load (j:=50) (ptr:=c.frame) (a:=c.frame+168) (word:=value) e
    (.Regidx 2) (.Regidx 17) 168 .x17 id rfl ok49 (e.readAligned _ _ ok49) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p49_2)) value49 put17 rfl (by decide) rfl
  have r49 : Recorded c (event c.base 49 (some (c.frame+168,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x2).map fun a => (a+168#64,8)) = _
    rw [p49_2]; rfl
  have fr48 : Same c p s m48 := Same.advance h.frame c.base 47 .x15 (key)
  have fr49 : Same c p s m49 := Same.advance fr48 c.base 48 .x16 (wire)
  have fr50 : Same c p s m50 := Same.advance fr49 c.base 49 .x17 (value)
  have mem : view p m50 = (view p t) := by
    simp only [m50,m49,m48,m47,kept_view,store_view e]
  have saved : Slots c s (view p m50) := by
    simp only [mem]
    exact h.saved
  refine ⟨m50,(r47 (r48 (r49 (.done _)))),⟨⟨l50.stable,fr50,saved⟩,l50.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m50,m49,m48,m47,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


end Libp2p.RpcSub.RISCV64
