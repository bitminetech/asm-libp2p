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

theorem getWindow (e : Boundary c p s)
    (h : At c p s t (c.base+408))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (c.a.row))
    (in6 : t.regs.get? .x16 = some (amount c.a.q))
    (fit72 : ∀ y, covers (c.a.row+72) 8 y → covers c.a.state c.a.extent y)
    (val97 : (view p t).read64 (c.a.row+72) = c.a.q.receive) :
    ∃ u, Segment c.base c.caller t (getWindowEvents c) u ∧ At c p s u (c.base+412) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some (amount c.a.q) ∧
      u.regs.get? .x17 = some (c.a.q.receive) := by
  let m102 := t
  have l102 : Live c p s m102 102 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p102_15 : m102.regs.get? .x15 = some (c.a.row) := by
    simp (disch := decide) only [m102,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]
  have ok102 : c.access (c.a.row+72) 8 := ⟨rfl,(.inr (.stateWord fit72))⟩
  have value102 : loadWord p m102 (c.a.row+72) = c.a.q.receive := by
    rw [readView]
    simp only [m102,kept_view,store_view e]
    exact val97
  let m103 := advanceRegister c.base 102 m102 .x17 (c.a.q.receive)
  obtain ⟨h102,l103⟩ := l102.load (j:=103) (ptr:=c.a.row) (a:=c.a.row+72) (word:=c.a.q.receive) e
    (.Regidx 15) (.Regidx 17) 72 .x17 id rfl ok102 (e.readAligned _ _ ok102) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans p102_15)) value102 put17 rfl (by decide) rfl
  have r102 : Recorded c (event c.base 102 (some (c.a.row+72,8))) m102 m103 := by
    apply h102.recorded
    change event c.base 102 ((m102.regs.get? .x15).map fun a => (a+72#64,8)) = _
    rw [p102_15]; rfl
  have fr103 : Same c p s m103 := Same.advance h.frame c.base 102 .x17 (c.a.q.receive)
  have mem : view p m103 = (view p t) := by
    simp only [m103,m102,kept_view,store_view e]
  have saved : Slots c s (view p m103) := by
    simp only [mem]
    exact h.saved
  refine ⟨m103,(r102 (.done _)),⟨⟨l103.stable,fr103,saved⟩,l103.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m103,m102,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]


theorem setLength (e : Boundary c p s)
    (h : At c p s t (c.base+420))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in6 : t.regs.get? .x16 = some (amount c.a.q)) :
    ∃ u, Segment c.base c.caller t (setLengthEvents c) u ∧ At c p s u (c.base+424) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1472) (amount c.a.q)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some (amount c.a.q) := by
  let m105 := t
  have l105 : Live c p s m105 105 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p105_14 : m105.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]
  have p105_16 : m105.regs.get? .x16 = some (amount c.a.q) := by
    simp (disch := decide) only [m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]
  have ok105 : c.writable (c.a.connection+1472) := (.inr (.field (i:=1472) (by decide)))
  let m106 := storeAdvanced p c.base 105 m105 (c.a.connection+1472) (amount c.a.q)
  obtain ⟨h105,l106⟩ := l105.store (j:=106) (ptr:=c.a.connection) (a:=c.a.connection+1472) (word:=amount c.a.q) e
    (.Regidx 16) (.Regidx 14) 1472 rfl ok105 (e.writeAligned _ ok105) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p105_14)) (reg16 _ _ ((prepare_read (by decide)).trans p105_16)) rfl
  have r105 : Recorded c (event c.base 105 (some (c.a.connection+1472,8))) m105 m106 := by
    apply h105.recorded
    change event c.base 105 ((m105.regs.get? .x14).map fun a => (a+1472#64,8)) = _
    rw [p105_14]; rfl
  have fr106 : Same c p s m106 := store_frame e h.frame ok105
  have mem : view p m106 = ((view p t).write64 (c.a.connection+1472) (amount c.a.q)) := by
    simp only [m106,m105,kept_view,store_view e]
  have saved : Slots c s (view p m106) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1472) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1472) (by decide)) hx))))]
  refine ⟨m106,(r105 (.done _)),⟨⟨l106.stable,fr106,saved⟩,l106.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]


theorem addCredit (e : Boundary c p s)
    (h : At c p s t (c.base+432)) (valid : found c.a.q)
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (c.a.row))
    (in6 : t.regs.get? .x16 = some (amount c.a.q))
    (fit64 : ∀ y, covers (c.a.row+64) 8 y → covers c.a.state c.a.extent y)
    (val105 : (view p t).read64 (c.a.row+64) = c.a.q.sent) :
    ∃ u, Segment c.base c.caller t (addCreditEvents c) u ∧ At c p s u (c.base+444) ∧
      (view p u) = ((view p t).write64 (c.a.row+64) ((c.a.q.sent + amount c.a.q))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  let m108 := t
  have l108 : Live c p s m108 108 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p108_15 : m108.regs.get? .x15 = some (c.a.row) := by
    simp (disch := decide) only [m108,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]
  have ok108 : c.access (c.a.row+64) 8 := ⟨rfl,(.inr (.stateWord fit64))⟩
  have value108 : loadWord p m108 (c.a.row+64) = c.a.q.sent := by
    rw [readView]
    simp only [m108,kept_view,store_view e]
    exact val105
  let m109 := advanceRegister c.base 108 m108 .x17 (c.a.q.sent)
  obtain ⟨h108,l109⟩ := l108.load (j:=109) (ptr:=c.a.row) (a:=c.a.row+64) (word:=c.a.q.sent) e
    (.Regidx 15) (.Regidx 17) 64 .x17 id rfl ok108 (e.readAligned _ _ ok108) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans p108_15)) value108 put17 rfl (by decide) rfl
  have r108 : Recorded c (event c.base 108 (some (c.a.row+64,8))) m108 m109 := by
    apply h108.recorded
    change event c.base 108 ((m108.regs.get? .x15).map fun a => (a+64#64,8)) = _
    rw [p108_15]; rfl
  have p109_17 : m109.regs.get? .x17 = some (c.a.q.sent) := by
    simp (disch := decide) only [m109,m108,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]
  have p109_16 : m109.regs.get? .x16 = some (amount c.a.q) := by
    simp (disch := decide) only [m109,m108,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]
  have ex109 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 109 m109) _ (.Regidx 17) (.Regidx 16) (.Regidx 17) .ADD (c.a.q.sent) (amount c.a.q)
    (reg17 _ _ ((prepare_read (by decide)).trans p109_17)) (reg16 _ _ ((prepare_read (by decide)).trans p109_16)) (put17 _ _)
  let m110 := advanceRegister c.base 109 m109 .x17 ((c.a.q.sent + amount c.a.q))
  obtain ⟨h109,l110⟩ := l109.writeReg (j:=110) e .x17 ((c.a.q.sent + amount c.a.q)) rfl (by decide) rfl ex109
  have r109 : Recorded c (event c.base 109) m109 m110 := h109.recorded rfl
  have p110_15 : m110.regs.get? .x15 = some (c.a.row) := by
    simp (disch := decide) only [m110,m109,m108,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]
  have p110_17 : m110.regs.get? .x17 = some ((c.a.q.sent + amount c.a.q)) := by
    simp (disch := decide) only [m110,m109,m108,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]
  have ok110 : c.writable (c.a.row+64) := (.inr (.send valid))
  let m111 := storeAdvanced p c.base 110 m110 (c.a.row+64) ((c.a.q.sent + amount c.a.q))
  obtain ⟨h110,l111⟩ := l110.store (j:=111) (ptr:=c.a.row) (a:=c.a.row+64) (word:=(c.a.q.sent + amount c.a.q)) e
    (.Regidx 17) (.Regidx 15) 64 rfl ok110 (e.writeAligned _ ok110) rfl
    (reg15 _ _ ((prepare_read (by decide)).trans p110_15)) (reg17 _ _ ((prepare_read (by decide)).trans p110_17)) rfl
  have r110 : Recorded c (event c.base 110 (some (c.a.row+64,8))) m110 m111 := by
    apply h110.recorded
    change event c.base 110 ((m110.regs.get? .x15).map fun a => (a+64#64,8)) = _
    rw [p110_15]; rfl
  have fr109 : Same c p s m109 := Same.advance h.frame c.base 108 .x17 (c.a.q.sent)
  have fr110 : Same c p s m110 := Same.advance fr109 c.base 109 .x17 ((c.a.q.sent + amount c.a.q))
  have fr111 : Same c p s m111 := store_frame e fr110 ok110
  have mem : view p m111 = ((view p t).write64 (c.a.row+64) ((c.a.q.sent + amount c.a.q))) := by
    simp only [m111,m110,m109,m108,kept_view,store_view e]
  have saved : Slots c s (view p m111) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    exact Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.row+64) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.send valid) hx))))
  refine ⟨m111,(r108 (r109 (r110 (.done _)))),⟨⟨l111.stable,fr111,saved⟩,l111.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m111,m110,m109,m108,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]


theorem finishArgs (e : Boundary c p s)
    (h : At c p s t (c.base+780))
    (in0 : t.regs.get? .x10 = some (c.a.state)) :
    ∃ u, Segment c.base c.caller t (finishArgsEvents c) u ∧ At c p s u (c.base+788) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+64) ∧
      u.regs.get? .x12 = some (c.a.actions) := by
  let m195 := t
  have l195 : Live c p s m195 195 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p195_2 : m195.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m195,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex195 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 195 m195) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p195_2)) (put11 _ _)
  let m196 := advanceRegister c.base 195 m195 .x11 (c.frame+64)
  obtain ⟨h195,l196⟩ := l195.writeReg (j:=196) e .x11 (c.frame+64) rfl (by decide) rfl ex195
  have r195 : Recorded c (event c.base 195) m195 m196 := h195.recorded rfl
  have p196_2 : m196.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m196,m195,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok196 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value196 : loadWord p m196 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m196,m195,kept_view,store_view e]
    exact h.saved.actions
  let m197 := advanceRegister c.base 196 m196 .x12 (c.a.actions)
  obtain ⟨h196,l197⟩ := l196.load (j:=197) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok196 (e.readAligned _ _ ok196) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p196_2)) value196 put12 rfl (by decide) rfl
  have r196 : Recorded c (event c.base 196 (some (c.frame+24,8))) m196 m197 := by
    apply h196.recorded
    change event c.base 196 ((m196.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p196_2]; rfl
  have fr196 : Same c p s m196 := Same.advance h.frame c.base 195 .x11 (c.frame+64)
  have fr197 : Same c p s m197 := Same.advance fr196 c.base 196 .x12 (c.a.actions)
  have mem : view p m197 = (view p t) := by
    simp only [m197,m196,m195,kept_view,store_view e]
  have saved : Slots c s (view p m197) := by
    simp only [mem]
    exact h.saved
  refine ⟨m197,(r195 (r196 (.done _))),⟨⟨l197.stable,fr197,saved⟩,l197.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m197,m196,m195,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


theorem failureArgs (e : Boundary c p s)
    (h : At c p s t (c.base+980)) :
    ∃ u, Segment c.base c.caller t (failureArgsEvents c) u ∧ At c p s u (c.base+996) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x12 = some (c.a.actions) ∧
      u.regs.get? .x13 = some (c.a.now) := by
  let m245 := t
  have l245 : Live c p s m245 245 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p245_2 : m245.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m245,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok245 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value245 : loadWord p m245 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m245,kept_view,store_view e]
    exact h.saved.state
  let m246 := advanceRegister c.base 245 m245 .x10 (c.a.state)
  obtain ⟨h245,l246⟩ := l245.load (j:=246) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok245 (e.readAligned _ _ ok245) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p245_2)) value245 put10 rfl (by decide) rfl
  have r245 : Recorded c (event c.base 245 (some (c.frame+16,8))) m245 m246 := by
    apply h245.recorded
    change event c.base 245 ((m245.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p245_2]; rfl
  have p246_2 : m246.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m246,m245,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok246 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value246 : loadWord p m246 (c.frame+56) = c.a.input := by
    rw [readView]
    simp only [m246,m245,kept_view,store_view e]
    exact h.saved.input
  let m247 := advanceRegister c.base 246 m246 .x11 (c.a.input)
  obtain ⟨h246,l247⟩ := l246.load (j:=247) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 11) 56 .x11 id rfl ok246 (e.readAligned _ _ ok246) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p246_2)) value246 put11 rfl (by decide) rfl
  have r246 : Recorded c (event c.base 246 (some (c.frame+56,8))) m246 m247 := by
    apply h246.recorded
    change event c.base 246 ((m246.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p246_2]; rfl
  have p247_2 : m247.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m247,m246,m245,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok247 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value247 : loadWord p m247 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m247,m246,m245,kept_view,store_view e]
    exact h.saved.actions
  let m248 := advanceRegister c.base 247 m247 .x12 (c.a.actions)
  obtain ⟨h247,l248⟩ := l247.load (j:=248) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok247 (e.readAligned _ _ ok247) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p247_2)) value247 put12 rfl (by decide) rfl
  have r247 : Recorded c (event c.base 247 (some (c.frame+24,8))) m247 m248 := by
    apply h247.recorded
    change event c.base 247 ((m247.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p247_2]; rfl
  have p248_2 : m248.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m248,m247,m246,m245,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok248 : c.access (c.frame+32) 8 := ⟨rfl,(.inl ⟨32,by decide,by decide,by decide,rfl⟩)⟩
  have value248 : loadWord p m248 (c.frame+32) = c.a.now := by
    rw [readView]
    simp only [m248,m247,m246,m245,kept_view,store_view e]
    exact h.saved.time
  let m249 := advanceRegister c.base 248 m248 .x13 (c.a.now)
  obtain ⟨h248,l249⟩ := l248.load (j:=249) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.now) e
    (.Regidx 2) (.Regidx 13) 32 .x13 id rfl ok248 (e.readAligned _ _ ok248) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p248_2)) value248 put13 rfl (by decide) rfl
  have r248 : Recorded c (event c.base 248 (some (c.frame+32,8))) m248 m249 := by
    apply h248.recorded
    change event c.base 248 ((m248.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p248_2]; rfl
  have fr246 : Same c p s m246 := Same.advance h.frame c.base 245 .x10 (c.a.state)
  have fr247 : Same c p s m247 := Same.advance fr246 c.base 246 .x11 (c.a.input)
  have fr248 : Same c p s m248 := Same.advance fr247 c.base 247 .x12 (c.a.actions)
  have fr249 : Same c p s m249 := Same.advance fr248 c.base 248 .x13 (c.a.now)
  have mem : view p m249 = (view p t) := by
    simp only [m249,m248,m247,m246,m245,kept_view,store_view e]
  have saved : Slots c s (view p m249) := by
    simp only [mem]
    exact h.saved
  refine ⟨m249,(r245 (r246 (r247 (r248 (.done _))))),⟨⟨l249.stable,fr249,saved⟩,l249.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m249,m248,m247,m246,m245,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem dropIndex (e : Boundary c p s)
    (h : At c p s t (c.base+796))
    (in4 : t.regs.get? .x14 = some (c.a.connection)) :
    ∃ u, Segment c.base c.caller t (dropIndexEvents c) u ∧ At c p s u (c.base+804) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1464) ((-1#64))) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  let m199 := t
  have l199 : Live c p s m199 199 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex199 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 199 m199) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 4095
    rfl (put15 _ _)
  let m200 := advanceRegister c.base 199 m199 .x15 ((-1#64))
  obtain ⟨h199,l200⟩ := l199.writeReg (j:=200) e .x15 ((-1#64)) rfl (by decide) rfl ex199
  have r199 : Recorded c (event c.base 199) m199 m200 := h199.recorded rfl
  have p200_14 : m200.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m200,m199,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p200_15 : m200.regs.get? .x15 = some ((-1#64)) := by
    simp (disch := decide) only [m200,m199,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok200 : c.writable (c.a.connection+1464) := (.inr (.field (i:=1464) (by decide)))
  let m201 := storeAdvanced p c.base 200 m200 (c.a.connection+1464) ((-1#64))
  obtain ⟨h200,l201⟩ := l200.store (j:=201) (ptr:=c.a.connection) (a:=c.a.connection+1464) (word:=(-1#64)) e
    (.Regidx 15) (.Regidx 14) 1464 rfl ok200 (e.writeAligned _ ok200) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p200_14)) (reg15 _ _ ((prepare_read (by decide)).trans p200_15)) rfl
  have r200 : Recorded c (event c.base 200 (some (c.a.connection+1464,8))) m200 m201 := by
    apply h200.recorded
    change event c.base 200 ((m200.regs.get? .x14).map fun a => (a+1464#64,8)) = _
    rw [p200_14]; rfl
  have fr200 : Same c p s m200 := Same.advance h.frame c.base 199 .x15 ((-1#64))
  have fr201 : Same c p s m201 := store_frame e fr200 ok200
  have mem : view p m201 = ((view p t).write64 (c.a.connection+1464) ((-1#64))) := by
    simp only [m201,m200,m199,kept_view,store_view e]
  have saved : Slots c s (view p m201) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1464) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1464) (by decide)) hx))))]
  refine ⟨m201,(r199 (r200 (.done _))),⟨⟨l201.stable,fr201,saved⟩,l201.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m201,m200,m199,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem getType (e : Boundary c p s)
    (h : At c p s t (c.base+804))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val199 : (view p t).read64 (c.frame+104) = kind c.a.q) :
    ∃ u, Segment c.base c.caller t (getTypeEvents c) u ∧ At c p s u (c.base+808) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some (kind c.a.q) := by
  let m201 := t
  have l201 : Live c p s m201 201 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p201_2 : m201.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m201,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok201 : c.access (c.frame+104) 8 := ⟨rfl,(.inl ⟨104,by decide,by decide,by decide,rfl⟩)⟩
  have value201 : loadWord p m201 (c.frame+104) = kind c.a.q := by
    rw [readView]
    simp only [m201,kept_view,store_view e]
    exact val199
  let m202 := advanceRegister c.base 201 m201 .x16 (kind c.a.q)
  obtain ⟨h201,l202⟩ := l201.load (j:=202) (ptr:=c.frame) (a:=c.frame+104) (word:=kind c.a.q) e
    (.Regidx 2) (.Regidx 16) 104 .x16 id rfl ok201 (e.readAligned _ _ ok201) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p201_2)) value201 put16 rfl (by decide) rfl
  have r201 : Recorded c (event c.base 201 (some (c.frame+104,8))) m201 m202 := by
    apply h201.recorded
    change event c.base 201 ((m201.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p201_2]; rfl
  have fr202 : Same c p s m202 := Same.advance h.frame c.base 201 .x16 (kind c.a.q)
  have mem : view p m202 = (view p t) := by
    simp only [m202,m201,kept_view,store_view e]
  have saved : Slots c s (view p m202) := by
    simp only [mem]
    exact h.saved
  refine ⟨m202,(r201 (.done _)),⟨⟨l202.stable,fr202,saved⟩,l202.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m202,m201,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem dropLength (e : Boundary c p s)
    (h : At c p s t (c.base+812))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val201 : (view p t).read64 (c.frame+40) = amount c.a.q) :
    ∃ u, Segment c.base c.caller t (dropLengthEvents c) u ∧ At c p s u (c.base+820) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1472) (amount c.a.q)) := by
  let m203 := t
  have l203 : Live c p s m203 203 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p203_2 : m203.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m203,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok203 : c.access (c.frame+40) 8 := ⟨rfl,(.inl ⟨40,by decide,by decide,by decide,rfl⟩)⟩
  have value203 : loadWord p m203 (c.frame+40) = amount c.a.q := by
    rw [readView]
    simp only [m203,kept_view,store_view e]
    exact val201
  let m204 := advanceRegister c.base 203 m203 .x16 (amount c.a.q)
  obtain ⟨h203,l204⟩ := l203.load (j:=204) (ptr:=c.frame) (a:=c.frame+40) (word:=amount c.a.q) e
    (.Regidx 2) (.Regidx 16) 40 .x16 id rfl ok203 (e.readAligned _ _ ok203) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p203_2)) value203 put16 rfl (by decide) rfl
  have r203 : Recorded c (event c.base 203 (some (c.frame+40,8))) m203 m204 := by
    apply h203.recorded
    change event c.base 203 ((m203.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p203_2]; rfl
  have p204_14 : m204.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m204,m203,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p204_16 : m204.regs.get? .x16 = some (amount c.a.q) := by
    simp (disch := decide) only [m204,m203,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok204 : c.writable (c.a.connection+1472) := (.inr (.field (i:=1472) (by decide)))
  let m205 := storeAdvanced p c.base 204 m204 (c.a.connection+1472) (amount c.a.q)
  obtain ⟨h204,l205⟩ := l204.store (j:=205) (ptr:=c.a.connection) (a:=c.a.connection+1472) (word:=amount c.a.q) e
    (.Regidx 16) (.Regidx 14) 1472 rfl ok204 (e.writeAligned _ ok204) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p204_14)) (reg16 _ _ ((prepare_read (by decide)).trans p204_16)) rfl
  have r204 : Recorded c (event c.base 204 (some (c.a.connection+1472,8))) m204 m205 := by
    apply h204.recorded
    change event c.base 204 ((m204.regs.get? .x14).map fun a => (a+1472#64,8)) = _
    rw [p204_14]; rfl
  have fr204 : Same c p s m204 := Same.advance h.frame c.base 203 .x16 (amount c.a.q)
  have fr205 : Same c p s m205 := store_frame e fr204 ok204
  have mem : view p m205 = ((view p t).write64 (c.a.connection+1472) (amount c.a.q)) := by
    simp only [m205,m204,m203,kept_view,store_view e]
  have saved : Slots c s (view p m205) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1472) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1472) (by decide)) hx))))]
  refine ⟨m205,(r203 (r204 (.done _))),⟨⟨l205.stable,fr205,saved⟩,l205.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m205,m204,m203,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


end Libp2p.YamuxFrame.RISCV64
