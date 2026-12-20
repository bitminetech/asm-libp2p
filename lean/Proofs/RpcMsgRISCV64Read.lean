import Models.RpcMsgRISCV64Events
import Proofs.RpcMsgRISCV64Scratch
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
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
    (h : At c p s t (c.base+108))
    (val27 : (view p t).read64 (c.frame+56) = x)
    (val32 : (view p t).read64 (c.frame+64) = y) :
    ∃ u, Segment c.base c.caller t (fieldArgsEvents c) u ∧ At c p s u (c.base+144) ∧
      (view p u) = (((view p t).write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) ∧
      u.regs.get? .x10 = some (((c.a.state + x) &&& (-8))) ∧
      u.regs.get? .x11 = some (c.frame+144) := by
  let m27 := t
  have l27 : Live c p s m27 27 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p27_2 : m27.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok27 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value27 : loadWord p m27 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m27,kept_view,store_view e]
    exact h.saved.state
  let m28 := advanceRegister c.base 27 m27 .x10 (c.a.state)
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok27 (e.readAligned _ _ ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p27_2)) value27 put10 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+16,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p27_2]; rfl
  have p28_2 : m28.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok28 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value28 : loadWord p m28 (c.frame+56) = x := by
    rw [readView]
    simp only [m28,m27,kept_view,store_view e]
    exact val27
  let m29 := advanceRegister c.base 28 m28 .x14 (x)
  obtain ⟨h28,l29⟩ := l28.load (j:=29) (ptr:=c.frame) (a:=c.frame+56) (word:=x) e
    (.Regidx 2) (.Regidx 14) 56 .x14 id rfl ok28 (e.readAligned _ _ ok28) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p28_2)) value28 put14 rfl (by decide) rfl
  have r28 : Recorded c (event c.base 28 (some (c.frame+56,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p28_2]; rfl
  have p29_10 : m29.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p29_14 : m29.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex29 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 29 m29) _ (.Regidx 10) (.Regidx 14) (.Regidx 10) .ADD (c.a.state) (x)
    (reg10 _ _ ((prepare_read (by decide)).trans p29_10)) (reg14 _ _ ((prepare_read (by decide)).trans p29_14)) (put10 _ _)
  let m30 := advanceRegister c.base 29 m29 .x10 ((c.a.state + x))
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x10 ((c.a.state + x)) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have p30_10 : m30.regs.get? .x10 = some ((c.a.state + x)) := by
    simp (disch := decide) only [m30,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex30 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 30 m30) _ (.Regidx 10) (.Regidx 10) .ANDI ((c.a.state + x)) 4088
    (reg10 _ _ ((prepare_read (by decide)).trans p30_10)) (put10 _ _)
  let m31 := advanceRegister c.base 30 m30 .x10 (((c.a.state + x) &&& (-8)))
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x10 (((c.a.state + x) &&& (-8))) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  have p31_14 : m31.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m31,m30,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex31 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 31 m31) _ (.Regidx 14) (.Regidx 14) .ANDI (x) 7
    (reg14 _ _ ((prepare_read (by decide)).trans p31_14)) (put14 _ _)
  let m32 := advanceRegister c.base 31 m31 .x14 ((x &&& 7))
  obtain ⟨h31,l32⟩ := l31.writeReg (j:=32) e .x14 ((x &&& 7)) rfl (by decide) rfl ex31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have p32_2 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p32_14 : m32.regs.get? .x14 = some ((x &&& 7)) := by
    simp (disch := decide) only [m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok32 : c.writable (c.frame+144) := (.inl ⟨144,by decide,by decide,by decide,rfl⟩)
  let m33 := storeAdvanced p c.base 32 m32 (c.frame+144) ((x &&& 7))
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (ptr:=c.frame) (a:=c.frame+144) (word:=(x &&& 7)) e
    (.Regidx 14) (.Regidx 2) 144 rfl ok32 (e.writeAligned _ ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p32_2)) (reg14 _ _ ((prepare_read (by decide)).trans p32_14)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+144,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map fun a => (a+144#64,8)) = _
    rw [p32_2]; rfl
  have p33_2 : m33.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok33 : c.access (c.frame+64) 8 := ⟨rfl,(.inl ⟨64,by decide,by decide,by decide,rfl⟩)⟩
  have value33 : loadWord p m33 (c.frame+64) = y := by
    rw [readView]
    simp only [m33,m32,m31,m30,m29,m28,m27,kept_view,store_view e]
    rw [savedWord e _ (c.frame+144) (c.frame+64) _ ⟨144,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val32
  let m34 := advanceRegister c.base 33 m33 .x15 (y)
  obtain ⟨h33,l34⟩ := l33.load (j:=34) (ptr:=c.frame) (a:=c.frame+64) (word:=y) e
    (.Regidx 2) (.Regidx 15) 64 .x15 id rfl ok33 (e.readAligned _ _ ok33) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p33_2)) value33 put15 rfl (by decide) rfl
  have r33 : Recorded c (event c.base 33 (some (c.frame+64,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p33_2]; rfl
  have p34_2 : m34.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p34_15 : m34.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok34 : c.writable (c.frame+152) := (.inl ⟨152,by decide,by decide,by decide,rfl⟩)
  let m35 := storeAdvanced p c.base 34 m34 (c.frame+152) (y)
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (ptr:=c.frame) (a:=c.frame+152) (word:=y) e
    (.Regidx 15) (.Regidx 2) 152 rfl ok34 (e.writeAligned _ ok34) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p34_2)) (reg15 _ _ ((prepare_read (by decide)).trans p34_15)) rfl
  have r34 : Recorded c (event c.base 34 (some (c.frame+152,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x2).map fun a => (a+152#64,8)) = _
    rw [p34_2]; rfl
  have p35_2 : m35.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex35 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 35 m35) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 144
    (read_x2 _ _ ((prepare_read (by decide)).trans p35_2)) (put11 _ _)
  let m36 := advanceRegister c.base 35 m35 .x11 (c.frame+144)
  obtain ⟨h35,l36⟩ := l35.writeReg (j:=36) e .x11 (c.frame+144) rfl (by decide) rfl ex35
  have r35 : Recorded c (event c.base 35) m35 m36 := h35.recorded rfl
  have fr28 : Same c p s m28 := Same.advance h.frame c.base 27 .x10 (c.a.state)
  have fr29 : Same c p s m29 := Same.advance fr28 c.base 28 .x14 (x)
  have fr30 : Same c p s m30 := Same.advance fr29 c.base 29 .x10 ((c.a.state + x))
  have fr31 : Same c p s m31 := Same.advance fr30 c.base 30 .x10 (((c.a.state + x) &&& (-8)))
  have fr32 : Same c p s m32 := Same.advance fr31 c.base 31 .x14 ((x &&& 7))
  have fr33 : Same c p s m33 := store_frame e fr32 ok32
  have fr34 : Same c p s m34 := Same.advance fr33 c.base 33 .x15 (y)
  have fr35 : Same c p s m35 := store_frame e fr34 ok34
  have fr36 : Same c p s m36 := Same.advance fr35 c.base 35 .x11 (c.frame+144)
  have mem : view p m36 = (((view p t).write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) := by
    simp only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,kept_view,store_view e]
  have saved : Slots c s (view p m36) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 144 (by decide) (by decide) (by decide) ((x &&& 7))) 152 (by decide) (by decide) (by decide) (y))
  refine ⟨m36,(r27 (r28 (r29 (r30 (r31 (r32 (r33 (r34 (r35 (.done _)))))))))),⟨⟨l36.stable,fr36,saved⟩,l36.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m36,m35,m34,m33,m32,m31,m30,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem fieldStatus (e : Boundary c p s)
    (h : At c p s t (c.base+148))
    (val36 : (view p t).read64 (c.frame+144) = x) :
    ∃ u, Segment c.base c.caller t (fieldStatusEvents c) u ∧ At c p s u (c.base+152) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) := by
  let m37 := t
  have l37 : Live c p s m37 37 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p37_2 : m37.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m37,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok37 : c.access (c.frame+144) 8 := ⟨rfl,(.inl ⟨144,by decide,by decide,by decide,rfl⟩)⟩
  have value37 : loadWord p m37 (c.frame+144) = x := by
    rw [readView]
    simp only [m37,kept_view,store_view e]
    exact val36
  let m38 := advanceRegister c.base 37 m37 .x14 (x)
  obtain ⟨h37,l38⟩ := l37.load (j:=38) (ptr:=c.frame) (a:=c.frame+144) (word:=x) e
    (.Regidx 2) (.Regidx 14) 144 .x14 id rfl ok37 (e.readAligned _ _ ok37) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p37_2)) value37 put14 rfl (by decide) rfl
  have r37 : Recorded c (event c.base 37 (some (c.frame+144,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x2).map fun a => (a+144#64,8)) = _
    rw [p37_2]; rfl
  have fr38 : Same c p s m38 := Same.advance h.frame c.base 37 .x14 (x)
  have mem : view p m38 = (view p t) := by
    simp only [m38,m37,kept_view,store_view e]
  have saved : Slots c s (view p m38) := by
    simp only [mem]
    exact h.saved
  refine ⟨m38,(r37 (.done _)),⟨⟨l38.stable,fr38,saved⟩,l38.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m38,m37,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem advanceField (e : Boundary c p s)
    (h : At c p s t (c.base+164))
    (val39 : (view p t).read64 (c.frame+56) = x)
    (val40 : (view p t).read64 (c.frame+64) = y)
    (val41 : (view p t).read64 (c.frame+184) = v) :
    ∃ u, Segment c.base c.caller t (advanceFieldEvents c) u ∧ At c p s u (c.base+192) ∧
      (view p u) = (((view p t).write64 (c.frame+64) ((y - v))).write64 (c.frame+56) ((v + x))) ∧
      u.regs.get? .x14 = some (x) := by
  let m41 := t
  have l41 : Live c p s m41 41 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p41_2 : m41.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok41 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value41 : loadWord p m41 (c.frame+56) = x := by
    rw [readView]
    simp only [m41,kept_view,store_view e]
    exact val39
  let m42 := advanceRegister c.base 41 m41 .x14 (x)
  obtain ⟨h41,l42⟩ := l41.load (j:=42) (ptr:=c.frame) (a:=c.frame+56) (word:=x) e
    (.Regidx 2) (.Regidx 14) 56 .x14 id rfl ok41 (e.readAligned _ _ ok41) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p41_2)) value41 put14 rfl (by decide) rfl
  have r41 : Recorded c (event c.base 41 (some (c.frame+56,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p41_2]; rfl
  have p42_2 : m42.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m42,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok42 : c.access (c.frame+64) 8 := ⟨rfl,(.inl ⟨64,by decide,by decide,by decide,rfl⟩)⟩
  have value42 : loadWord p m42 (c.frame+64) = y := by
    rw [readView]
    simp only [m42,m41,kept_view,store_view e]
    exact val40
  let m43 := advanceRegister c.base 42 m42 .x15 (y)
  obtain ⟨h42,l43⟩ := l42.load (j:=43) (ptr:=c.frame) (a:=c.frame+64) (word:=y) e
    (.Regidx 2) (.Regidx 15) 64 .x15 id rfl ok42 (e.readAligned _ _ ok42) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p42_2)) value42 put15 rfl (by decide) rfl
  have r42 : Recorded c (event c.base 42 (some (c.frame+64,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p42_2]; rfl
  have p43_2 : m43.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok43 : c.access (c.frame+184) 8 := ⟨rfl,(.inl ⟨184,by decide,by decide,by decide,rfl⟩)⟩
  have value43 : loadWord p m43 (c.frame+184) = v := by
    rw [readView]
    simp only [m43,m42,m41,kept_view,store_view e]
    exact val41
  let m44 := advanceRegister c.base 43 m43 .x16 (v)
  obtain ⟨h43,l44⟩ := l43.load (j:=44) (ptr:=c.frame) (a:=c.frame+184) (word:=v) e
    (.Regidx 2) (.Regidx 16) 184 .x16 id rfl ok43 (e.readAligned _ _ ok43) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p43_2)) value43 put16 rfl (by decide) rfl
  have r43 : Recorded c (event c.base 43 (some (c.frame+184,8))) m43 m44 := by
    apply h43.recorded
    change event c.base 43 ((m43.regs.get? .x2).map fun a => (a+184#64,8)) = _
    rw [p43_2]; rfl
  have p44_15 : m44.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p44_16 : m44.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex44 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 44 m44) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .SUB (y) (v)
    (reg15 _ _ ((prepare_read (by decide)).trans p44_15)) (reg16 _ _ ((prepare_read (by decide)).trans p44_16)) (put15 _ _)
  let m45 := advanceRegister c.base 44 m44 .x15 ((y - v))
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x15 ((y - v)) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  have p45_2 : m45.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p45_15 : m45.regs.get? .x15 = some ((y - v)) := by
    simp (disch := decide) only [m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok45 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m46 := storeAdvanced p c.base 45 m45 (c.frame+64) ((y - v))
  obtain ⟨h45,l46⟩ := l45.store (j:=46) (ptr:=c.frame) (a:=c.frame+64) (word:=(y - v)) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok45 (e.writeAligned _ ok45) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p45_2)) (reg15 _ _ ((prepare_read (by decide)).trans p45_15)) rfl
  have r45 : Recorded c (event c.base 45 (some (c.frame+64,8))) m45 m46 := by
    apply h45.recorded
    change event c.base 45 ((m45.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p45_2]; rfl
  have p46_16 : m46.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p46_14 : m46.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m46,m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex46 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 46 m46) _ (.Regidx 16) (.Regidx 14) (.Regidx 16) .ADD (v) (x)
    (reg16 _ _ ((prepare_read (by decide)).trans p46_16)) (reg14 _ _ ((prepare_read (by decide)).trans p46_14)) (put16 _ _)
  let m47 := advanceRegister c.base 46 m46 .x16 ((v + x))
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x16 ((v + x)) rfl (by decide) rfl ex46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have p47_2 : m47.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p47_16 : m47.regs.get? .x16 = some ((v + x)) := by
    simp (disch := decide) only [m47,m46,m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok47 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,by decide,rfl⟩)
  let m48 := storeAdvanced p c.base 47 m47 (c.frame+56) ((v + x))
  obtain ⟨h47,l48⟩ := l47.store (j:=48) (ptr:=c.frame) (a:=c.frame+56) (word:=(v + x)) e
    (.Regidx 16) (.Regidx 2) 56 rfl ok47 (e.writeAligned _ ok47) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p47_2)) (reg16 _ _ ((prepare_read (by decide)).trans p47_16)) rfl
  have r47 : Recorded c (event c.base 47 (some (c.frame+56,8))) m47 m48 := by
    apply h47.recorded
    change event c.base 47 ((m47.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p47_2]; rfl
  have fr42 : Same c p s m42 := Same.advance h.frame c.base 41 .x14 (x)
  have fr43 : Same c p s m43 := Same.advance fr42 c.base 42 .x15 (y)
  have fr44 : Same c p s m44 := Same.advance fr43 c.base 43 .x16 (v)
  have fr45 : Same c p s m45 := Same.advance fr44 c.base 44 .x15 ((y - v))
  have fr46 : Same c p s m46 := store_frame e fr45 ok45
  have fr47 : Same c p s m47 := Same.advance fr46 c.base 46 .x16 ((v + x))
  have fr48 : Same c p s m48 := store_frame e fr47 ok47
  have mem : view p m48 = (((view p t).write64 (c.frame+64) ((y - v))).write64 (c.frame+56) ((v + x))) := by
    simp only [m48,m47,m46,m45,m44,m43,m42,m41,kept_view,store_view e]
  have saved : Slots c s (view p m48) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) ((y - v))) 56 (by decide) (by decide) (by decide) ((v + x)))
  refine ⟨m48,(r41 (r42 (r43 (r44 (r45 (r46 (r47 (.done _)))))))),⟨⟨l48.stable,fr48,saved⟩,l48.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m48,m47,m46,m45,m44,m43,m42,m41,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem fieldData (e : Boundary c p s) (key wire value : Word)
    (h : At c p s t (c.base+192))
    (in4 : t.regs.get? .x14 = some (x))
    (val46 : (view p t).read64 (c.frame+152) = key)
    (val47 : (view p t).read64 (c.frame+160) = wire)
    (val48 : (view p t).read64 (c.frame+168) = value) :
    ∃ u, Segment c.base c.caller t (fieldDataEvents c) u ∧ At c p s u (c.base+204) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some (key) ∧
      u.regs.get? .x16 = some (wire) ∧
      u.regs.get? .x17 = some (value) := by
  let m48 := t
  have l48 : Live c p s m48 48 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p48_2 : m48.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m48,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok48 : c.access (c.frame+152) 8 := ⟨rfl,(.inl ⟨152,by decide,by decide,by decide,rfl⟩)⟩
  have value48 : loadWord p m48 (c.frame+152) = key := by
    rw [readView]
    simp only [m48,kept_view,store_view e]
    exact val46
  let m49 := advanceRegister c.base 48 m48 .x15 (key)
  obtain ⟨h48,l49⟩ := l48.load (j:=49) (ptr:=c.frame) (a:=c.frame+152) (word:=key) e
    (.Regidx 2) (.Regidx 15) 152 .x15 id rfl ok48 (e.readAligned _ _ ok48) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p48_2)) value48 put15 rfl (by decide) rfl
  have r48 : Recorded c (event c.base 48 (some (c.frame+152,8))) m48 m49 := by
    apply h48.recorded
    change event c.base 48 ((m48.regs.get? .x2).map fun a => (a+152#64,8)) = _
    rw [p48_2]; rfl
  have p49_2 : m49.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m49,m48,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok49 : c.access (c.frame+160) 8 := ⟨rfl,(.inl ⟨160,by decide,by decide,by decide,rfl⟩)⟩
  have value49 : loadWord p m49 (c.frame+160) = wire := by
    rw [readView]
    simp only [m49,m48,kept_view,store_view e]
    exact val47
  let m50 := advanceRegister c.base 49 m49 .x16 (wire)
  obtain ⟨h49,l50⟩ := l49.load (j:=50) (ptr:=c.frame) (a:=c.frame+160) (word:=wire) e
    (.Regidx 2) (.Regidx 16) 160 .x16 id rfl ok49 (e.readAligned _ _ ok49) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p49_2)) value49 put16 rfl (by decide) rfl
  have r49 : Recorded c (event c.base 49 (some (c.frame+160,8))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x2).map fun a => (a+160#64,8)) = _
    rw [p49_2]; rfl
  have p50_2 : m50.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m50,m49,m48,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok50 : c.access (c.frame+168) 8 := ⟨rfl,(.inl ⟨168,by decide,by decide,by decide,rfl⟩)⟩
  have value50 : loadWord p m50 (c.frame+168) = value := by
    rw [readView]
    simp only [m50,m49,m48,kept_view,store_view e]
    exact val48
  let m51 := advanceRegister c.base 50 m50 .x17 (value)
  obtain ⟨h50,l51⟩ := l50.load (j:=51) (ptr:=c.frame) (a:=c.frame+168) (word:=value) e
    (.Regidx 2) (.Regidx 17) 168 .x17 id rfl ok50 (e.readAligned _ _ ok50) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p50_2)) value50 put17 rfl (by decide) rfl
  have r50 : Recorded c (event c.base 50 (some (c.frame+168,8))) m50 m51 := by
    apply h50.recorded
    change event c.base 50 ((m50.regs.get? .x2).map fun a => (a+168#64,8)) = _
    rw [p50_2]; rfl
  have fr49 : Same c p s m49 := Same.advance h.frame c.base 48 .x15 (key)
  have fr50 : Same c p s m50 := Same.advance fr49 c.base 49 .x16 (wire)
  have fr51 : Same c p s m51 := Same.advance fr50 c.base 50 .x17 (value)
  have mem : view p m51 = (view p t) := by
    simp only [m51,m50,m49,m48,kept_view,store_view e]
  have saved : Slots c s (view p m51) := by
    simp only [mem]
    exact h.saved
  refine ⟨m51,(r48 (r49 (r50 (.done _)))),⟨⟨l51.stable,fr51,saved⟩,l51.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m51,m50,m49,m48,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


end Libp2p.RpcMsg.RISCV64
