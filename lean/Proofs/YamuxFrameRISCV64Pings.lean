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

theorem testSyn (e : Boundary c p s)
    (h : At c p s t (c.base+824))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (amount c.a.q))
    (val205 : (view p t).read64 (c.frame+112) = flags c.a.q) :
    ∃ u, Segment c.base c.caller t (testSynEvents c) u ∧ At c p s u (c.base+832) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (amount c.a.q) ∧
      u.regs.get? .x16 = some ((flags c.a.q &&& 1)) := by
  let m206 := t
  have l206 : Live c p s m206 206 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p206_2 : m206.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m206,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have ok206 : c.access (c.frame+112) 8 := ⟨rfl,(.inl ⟨112,by decide,by decide,by decide,rfl⟩)⟩
  have value206 : loadWord p m206 (c.frame+112) = flags c.a.q := by
    rw [readView]
    simp only [m206,kept_view,store_view e]
    exact val205
  let m207 := advanceRegister c.base 206 m206 .x16 (flags c.a.q)
  obtain ⟨h206,l207⟩ := l206.load (j:=207) (ptr:=c.frame) (a:=c.frame+112) (word:=flags c.a.q) e
    (.Regidx 2) (.Regidx 16) 112 .x16 id rfl ok206 (e.readAligned _ _ ok206) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p206_2)) value206 put16 rfl (by decide) rfl
  have r206 : Recorded c (event c.base 206 (some (c.frame+112,8))) m206 m207 := by
    apply h206.recorded
    change event c.base 206 ((m206.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p206_2]; rfl
  have p207_16 : m207.regs.get? .x16 = some (flags c.a.q) := by
    simp (disch := decide) only [m207,m206,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have ex207 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 207 m207) _ (.Regidx 16) (.Regidx 16) .ANDI (flags c.a.q) 1
    (reg16 _ _ ((prepare_read (by decide)).trans p207_16)) (put16 _ _)
  let m208 := advanceRegister c.base 207 m207 .x16 ((flags c.a.q &&& 1))
  obtain ⟨h207,l208⟩ := l207.writeReg (j:=208) e .x16 ((flags c.a.q &&& 1)) rfl (by decide) rfl ex207
  have r207 : Recorded c (event c.base 207) m207 m208 := h207.recorded rfl
  have fr207 : Same c p s m207 := Same.advance h.frame c.base 206 .x16 (flags c.a.q)
  have fr208 : Same c p s m208 := Same.advance fr207 c.base 207 .x16 ((flags c.a.q &&& 1))
  have mem : view p m208 = (view p t) := by
    simp only [m208,m207,m206,kept_view,store_view e]
  have saved : Slots c s (view p m208) := by
    simp only [mem]
    exact h.saved
  refine ⟨m208,(r206 (r207 (.done _))),⟨⟨l208.stable,fr208,saved⟩,l208.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m208,m207,m206,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]


theorem getCount (e : Boundary c p s)
    (h : At c p s t (c.base+836))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (amount c.a.q))
    (fit1496 : ∀ y, covers (c.a.connection+1496) 8 y → covers c.a.state c.a.extent y)
    (val208 : (view p t).read64 (c.a.connection+1496) = c.a.q.count) :
    ∃ u, Segment c.base c.caller t (getCountEvents c) u ∧ At c p s u (c.base+840) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (amount c.a.q) ∧
      u.regs.get? .x16 = some (c.a.q.count) := by
  let m209 := t
  have l209 : Live c p s m209 209 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p209_14 : m209.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m209,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have ok209 : c.access (c.a.connection+1496) 8 := ⟨rfl,(.inr (.stateWord fit1496))⟩
  have value209 : loadWord p m209 (c.a.connection+1496) = c.a.q.count := by
    rw [readView]
    simp only [m209,kept_view,store_view e]
    exact val208
  let m210 := advanceRegister c.base 209 m209 .x16 (c.a.q.count)
  obtain ⟨h209,l210⟩ := l209.load (j:=210) (ptr:=c.a.connection) (a:=c.a.connection+1496) (word:=c.a.q.count) e
    (.Regidx 14) (.Regidx 16) 1496 .x16 id rfl ok209 (e.readAligned _ _ ok209) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p209_14)) value209 put16 rfl (by decide) rfl
  have r209 : Recorded c (event c.base 209 (some (c.a.connection+1496,8))) m209 m210 := by
    apply h209.recorded
    change event c.base 209 ((m209.regs.get? .x14).map fun a => (a+1496#64,8)) = _
    rw [p209_14]; rfl
  have fr210 : Same c p s m210 := Same.advance h.frame c.base 209 .x16 (c.a.q.count)
  have mem : view p m210 = (view p t) := by
    simp only [m210,m209,kept_view,store_view e]
  have saved : Slots c s (view p m210) := by
    simp only [mem]
    exact h.saved
  refine ⟨m210,(r209 (.done _)),⟨⟨l210.stable,fr210,saved⟩,l210.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m210,m209,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]


theorem ping0 (e : Boundary c p s)
    (h : At c p s t (c.base+860))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (amount c.a.q))
    (in6 : t.regs.get? .x16 = some (c.a.q.count))
    (fit1504 : ∀ y, covers (c.a.connection+1504) 8 y → covers c.a.state c.a.extent y)
    (val212 : (view p t).read64 (c.a.connection+1504) = c.a.q.low) :
    ∃ u, Segment c.base c.caller t (ping0Events c) u ∧ At c p s u (c.base+880) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1504) ((((c.a.q.low >>> 32) <<< 32) ||| amount c.a.q))) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some (c.a.q.count) := by
  let m215 := t
  have l215 : Live c p s m215 215 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p215_14 : m215.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m215,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ok215 : c.access (c.a.connection+1504) 8 := ⟨rfl,(.inr (.stateWord fit1504))⟩
  have value215 : loadWord p m215 (c.a.connection+1504) = c.a.q.low := by
    rw [readView]
    simp only [m215,kept_view,store_view e]
    exact val212
  let m216 := advanceRegister c.base 215 m215 .x17 (c.a.q.low)
  obtain ⟨h215,l216⟩ := l215.load (j:=216) (ptr:=c.a.connection) (a:=c.a.connection+1504) (word:=c.a.q.low) e
    (.Regidx 14) (.Regidx 17) 1504 .x17 id rfl ok215 (e.readAligned _ _ ok215) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p215_14)) value215 put17 rfl (by decide) rfl
  have r215 : Recorded c (event c.base 215 (some (c.a.connection+1504,8))) m215 m216 := by
    apply h215.recorded
    change event c.base 215 ((m215.regs.get? .x14).map fun a => (a+1504#64,8)) = _
    rw [p215_14]; rfl
  have p216_17 : m216.regs.get? .x17 = some (c.a.q.low) := by
    simp (disch := decide) only [m216,m215,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex216 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 216 m216) _ (.Regidx 17) (.Regidx 17) .SRLI (c.a.q.low) 32
    (reg17 _ _ ((prepare_read (by decide)).trans p216_17)) (put17 _ _)
  let m217 := advanceRegister c.base 216 m216 .x17 ((c.a.q.low >>> 32))
  obtain ⟨h216,l217⟩ := l216.writeReg (j:=217) e .x17 ((c.a.q.low >>> 32)) rfl (by decide) rfl ex216
  have r216 : Recorded c (event c.base 216) m216 m217 := h216.recorded rfl
  have p217_17 : m217.regs.get? .x17 = some ((c.a.q.low >>> 32)) := by
    simp (disch := decide) only [m217,m216,m215,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex217 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 217 m217) _ (.Regidx 17) (.Regidx 17) .SLLI ((c.a.q.low >>> 32)) 32
    (reg17 _ _ ((prepare_read (by decide)).trans p217_17)) (put17 _ _)
  let m218 := advanceRegister c.base 217 m217 .x17 (((c.a.q.low >>> 32) <<< 32))
  obtain ⟨h217,l218⟩ := l217.writeReg (j:=218) e .x17 (((c.a.q.low >>> 32) <<< 32)) rfl (by decide) rfl ex217
  have r217 : Recorded c (event c.base 217) m217 m218 := h217.recorded rfl
  have p218_17 : m218.regs.get? .x17 = some (((c.a.q.low >>> 32) <<< 32)) := by
    simp (disch := decide) only [m218,m217,m216,m215,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have p218_15 : m218.regs.get? .x15 = some (amount c.a.q) := by
    simp (disch := decide) only [m218,m217,m216,m215,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex218 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 218 m218) _ (.Regidx 17) (.Regidx 15) (.Regidx 17) .OR (((c.a.q.low >>> 32) <<< 32)) (amount c.a.q)
    (reg17 _ _ ((prepare_read (by decide)).trans p218_17)) (reg15 _ _ ((prepare_read (by decide)).trans p218_15)) (put17 _ _)
  let m219 := advanceRegister c.base 218 m218 .x17 ((((c.a.q.low >>> 32) <<< 32) ||| amount c.a.q))
  obtain ⟨h218,l219⟩ := l218.writeReg (j:=219) e .x17 ((((c.a.q.low >>> 32) <<< 32) ||| amount c.a.q)) rfl (by decide) rfl ex218
  have r218 : Recorded c (event c.base 218) m218 m219 := h218.recorded rfl
  have p219_14 : m219.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m219,m218,m217,m216,m215,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have p219_17 : m219.regs.get? .x17 = some ((((c.a.q.low >>> 32) <<< 32) ||| amount c.a.q)) := by
    simp (disch := decide) only [m219,m218,m217,m216,m215,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ok219 : c.writable (c.a.connection+1504) := (.inr (.field (i:=1504) (by decide)))
  let m220 := storeAdvanced p c.base 219 m219 (c.a.connection+1504) ((((c.a.q.low >>> 32) <<< 32) ||| amount c.a.q))
  obtain ⟨h219,l220⟩ := l219.store (j:=220) (ptr:=c.a.connection) (a:=c.a.connection+1504) (word:=(((c.a.q.low >>> 32) <<< 32) ||| amount c.a.q)) e
    (.Regidx 17) (.Regidx 14) 1504 rfl ok219 (e.writeAligned _ ok219) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p219_14)) (reg17 _ _ ((prepare_read (by decide)).trans p219_17)) rfl
  have r219 : Recorded c (event c.base 219 (some (c.a.connection+1504,8))) m219 m220 := by
    apply h219.recorded
    change event c.base 219 ((m219.regs.get? .x14).map fun a => (a+1504#64,8)) = _
    rw [p219_14]; rfl
  have fr216 : Same c p s m216 := Same.advance h.frame c.base 215 .x17 (c.a.q.low)
  have fr217 : Same c p s m217 := Same.advance fr216 c.base 216 .x17 ((c.a.q.low >>> 32))
  have fr218 : Same c p s m218 := Same.advance fr217 c.base 217 .x17 (((c.a.q.low >>> 32) <<< 32))
  have fr219 : Same c p s m219 := Same.advance fr218 c.base 218 .x17 ((((c.a.q.low >>> 32) <<< 32) ||| amount c.a.q))
  have fr220 : Same c p s m220 := store_frame e fr219 ok219
  have mem : view p m220 = ((view p t).write64 (c.a.connection+1504) ((((c.a.q.low >>> 32) <<< 32) ||| amount c.a.q))) := by
    simp only [m220,m219,m218,m217,m216,m215,kept_view,store_view e]
  have saved : Slots c s (view p m220) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1504) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1504) (by decide)) hx))))]
  refine ⟨m220,(r215 (r216 (r217 (r218 (r219 (.done _)))))),⟨⟨l220.stable,fr220,saved⟩,l220.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m220,m219,m218,m217,m216,m215,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


theorem ping1 (e : Boundary c p s)
    (h : At c p s t (c.base+884))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (amount c.a.q))
    (in6 : t.regs.get? .x16 = some (c.a.q.count))
    (fit1504 : ∀ y, covers (c.a.connection+1504) 8 y → covers c.a.state c.a.extent y)
    (val219 : (view p t).read64 (c.a.connection+1504) = c.a.q.low) :
    ∃ u, Segment c.base c.caller t (ping1Events c) u ∧ At c p s u (c.base+908) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1504) ((((c.a.q.low <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some (c.a.q.count) := by
  let m221 := t
  have l221 : Live c p s m221 221 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p221_14 : m221.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ok221 : c.access (c.a.connection+1504) 8 := ⟨rfl,(.inr (.stateWord fit1504))⟩
  have value221 : loadWord p m221 (c.a.connection+1504) = c.a.q.low := by
    rw [readView]
    simp only [m221,kept_view,store_view e]
    exact val219
  let m222 := advanceRegister c.base 221 m221 .x17 (c.a.q.low)
  obtain ⟨h221,l222⟩ := l221.load (j:=222) (ptr:=c.a.connection) (a:=c.a.connection+1504) (word:=c.a.q.low) e
    (.Regidx 14) (.Regidx 17) 1504 .x17 id rfl ok221 (e.readAligned _ _ ok221) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p221_14)) value221 put17 rfl (by decide) rfl
  have r221 : Recorded c (event c.base 221 (some (c.a.connection+1504,8))) m221 m222 := by
    apply h221.recorded
    change event c.base 221 ((m221.regs.get? .x14).map fun a => (a+1504#64,8)) = _
    rw [p221_14]; rfl
  have p222_17 : m222.regs.get? .x17 = some (c.a.q.low) := by
    simp (disch := decide) only [m222,m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex222 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 222 m222) _ (.Regidx 17) (.Regidx 17) .SLLI (c.a.q.low) 32
    (reg17 _ _ ((prepare_read (by decide)).trans p222_17)) (put17 _ _)
  let m223 := advanceRegister c.base 222 m222 .x17 ((c.a.q.low <<< 32))
  obtain ⟨h222,l223⟩ := l222.writeReg (j:=223) e .x17 ((c.a.q.low <<< 32)) rfl (by decide) rfl ex222
  have r222 : Recorded c (event c.base 222) m222 m223 := h222.recorded rfl
  have p223_17 : m223.regs.get? .x17 = some ((c.a.q.low <<< 32)) := by
    simp (disch := decide) only [m223,m222,m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex223 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 223 m223) _ (.Regidx 17) (.Regidx 17) .SRLI ((c.a.q.low <<< 32)) 32
    (reg17 _ _ ((prepare_read (by decide)).trans p223_17)) (put17 _ _)
  let m224 := advanceRegister c.base 223 m223 .x17 (((c.a.q.low <<< 32) >>> 32))
  obtain ⟨h223,l224⟩ := l223.writeReg (j:=224) e .x17 (((c.a.q.low <<< 32) >>> 32)) rfl (by decide) rfl ex223
  have r223 : Recorded c (event c.base 223) m223 m224 := h223.recorded rfl
  have p224_15 : m224.regs.get? .x15 = some (amount c.a.q) := by
    simp (disch := decide) only [m224,m223,m222,m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex224 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 224 m224) _ (.Regidx 15) (.Regidx 15) .SLLI (amount c.a.q) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p224_15)) (put15 _ _)
  let m225 := advanceRegister c.base 224 m224 .x15 ((amount c.a.q <<< 32))
  obtain ⟨h224,l225⟩ := l224.writeReg (j:=225) e .x15 ((amount c.a.q <<< 32)) rfl (by decide) rfl ex224
  have r224 : Recorded c (event c.base 224) m224 m225 := h224.recorded rfl
  have p225_17 : m225.regs.get? .x17 = some (((c.a.q.low <<< 32) >>> 32)) := by
    simp (disch := decide) only [m225,m224,m223,m222,m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have p225_15 : m225.regs.get? .x15 = some ((amount c.a.q <<< 32)) := by
    simp (disch := decide) only [m225,m224,m223,m222,m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex225 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 225 m225) _ (.Regidx 17) (.Regidx 15) (.Regidx 17) .OR (((c.a.q.low <<< 32) >>> 32)) ((amount c.a.q <<< 32))
    (reg17 _ _ ((prepare_read (by decide)).trans p225_17)) (reg15 _ _ ((prepare_read (by decide)).trans p225_15)) (put17 _ _)
  let m226 := advanceRegister c.base 225 m225 .x17 ((((c.a.q.low <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))
  obtain ⟨h225,l226⟩ := l225.writeReg (j:=226) e .x17 ((((c.a.q.low <<< 32) >>> 32) ||| (amount c.a.q <<< 32))) rfl (by decide) rfl ex225
  have r225 : Recorded c (event c.base 225) m225 m226 := h225.recorded rfl
  have p226_14 : m226.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m226,m225,m224,m223,m222,m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have p226_17 : m226.regs.get? .x17 = some ((((c.a.q.low <<< 32) >>> 32) ||| (amount c.a.q <<< 32))) := by
    simp (disch := decide) only [m226,m225,m224,m223,m222,m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ok226 : c.writable (c.a.connection+1504) := (.inr (.field (i:=1504) (by decide)))
  let m227 := storeAdvanced p c.base 226 m226 (c.a.connection+1504) ((((c.a.q.low <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))
  obtain ⟨h226,l227⟩ := l226.store (j:=227) (ptr:=c.a.connection) (a:=c.a.connection+1504) (word:=(((c.a.q.low <<< 32) >>> 32) ||| (amount c.a.q <<< 32))) e
    (.Regidx 17) (.Regidx 14) 1504 rfl ok226 (e.writeAligned _ ok226) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p226_14)) (reg17 _ _ ((prepare_read (by decide)).trans p226_17)) rfl
  have r226 : Recorded c (event c.base 226 (some (c.a.connection+1504,8))) m226 m227 := by
    apply h226.recorded
    change event c.base 226 ((m226.regs.get? .x14).map fun a => (a+1504#64,8)) = _
    rw [p226_14]; rfl
  have fr222 : Same c p s m222 := Same.advance h.frame c.base 221 .x17 (c.a.q.low)
  have fr223 : Same c p s m223 := Same.advance fr222 c.base 222 .x17 ((c.a.q.low <<< 32))
  have fr224 : Same c p s m224 := Same.advance fr223 c.base 223 .x17 (((c.a.q.low <<< 32) >>> 32))
  have fr225 : Same c p s m225 := Same.advance fr224 c.base 224 .x15 ((amount c.a.q <<< 32))
  have fr226 : Same c p s m226 := Same.advance fr225 c.base 225 .x17 ((((c.a.q.low <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))
  have fr227 : Same c p s m227 := store_frame e fr226 ok226
  have mem : view p m227 = ((view p t).write64 (c.a.connection+1504) ((((c.a.q.low <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))) := by
    simp only [m227,m226,m225,m224,m223,m222,m221,kept_view,store_view e]
  have saved : Slots c s (view p m227) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1504) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1504) (by decide)) hx))))]
  refine ⟨m227,(r221 (r222 (r223 (r224 (r225 (r226 (.done _))))))),⟨⟨l227.stable,fr227,saved⟩,l227.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m227,m226,m225,m224,m223,m222,m221,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


theorem ping2 (e : Boundary c p s)
    (h : At c p s t (c.base+920))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (amount c.a.q))
    (in6 : t.regs.get? .x16 = some (c.a.q.count))
    (fit1512 : ∀ y, covers (c.a.connection+1512) 8 y → covers c.a.state c.a.extent y)
    (val228 : (view p t).read64 (c.a.connection+1512) = c.a.q.high) :
    ∃ u, Segment c.base c.caller t (ping2Events c) u ∧ At c p s u (c.base+940) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1512) ((((c.a.q.high >>> 32) <<< 32) ||| amount c.a.q))) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some (c.a.q.count) := by
  let m230 := t
  have l230 : Live c p s m230 230 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p230_14 : m230.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m230,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ok230 : c.access (c.a.connection+1512) 8 := ⟨rfl,(.inr (.stateWord fit1512))⟩
  have value230 : loadWord p m230 (c.a.connection+1512) = c.a.q.high := by
    rw [readView]
    simp only [m230,kept_view,store_view e]
    exact val228
  let m231 := advanceRegister c.base 230 m230 .x17 (c.a.q.high)
  obtain ⟨h230,l231⟩ := l230.load (j:=231) (ptr:=c.a.connection) (a:=c.a.connection+1512) (word:=c.a.q.high) e
    (.Regidx 14) (.Regidx 17) 1512 .x17 id rfl ok230 (e.readAligned _ _ ok230) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p230_14)) value230 put17 rfl (by decide) rfl
  have r230 : Recorded c (event c.base 230 (some (c.a.connection+1512,8))) m230 m231 := by
    apply h230.recorded
    change event c.base 230 ((m230.regs.get? .x14).map fun a => (a+1512#64,8)) = _
    rw [p230_14]; rfl
  have p231_17 : m231.regs.get? .x17 = some (c.a.q.high) := by
    simp (disch := decide) only [m231,m230,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex231 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 231 m231) _ (.Regidx 17) (.Regidx 17) .SRLI (c.a.q.high) 32
    (reg17 _ _ ((prepare_read (by decide)).trans p231_17)) (put17 _ _)
  let m232 := advanceRegister c.base 231 m231 .x17 ((c.a.q.high >>> 32))
  obtain ⟨h231,l232⟩ := l231.writeReg (j:=232) e .x17 ((c.a.q.high >>> 32)) rfl (by decide) rfl ex231
  have r231 : Recorded c (event c.base 231) m231 m232 := h231.recorded rfl
  have p232_17 : m232.regs.get? .x17 = some ((c.a.q.high >>> 32)) := by
    simp (disch := decide) only [m232,m231,m230,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex232 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 232 m232) _ (.Regidx 17) (.Regidx 17) .SLLI ((c.a.q.high >>> 32)) 32
    (reg17 _ _ ((prepare_read (by decide)).trans p232_17)) (put17 _ _)
  let m233 := advanceRegister c.base 232 m232 .x17 (((c.a.q.high >>> 32) <<< 32))
  obtain ⟨h232,l233⟩ := l232.writeReg (j:=233) e .x17 (((c.a.q.high >>> 32) <<< 32)) rfl (by decide) rfl ex232
  have r232 : Recorded c (event c.base 232) m232 m233 := h232.recorded rfl
  have p233_17 : m233.regs.get? .x17 = some (((c.a.q.high >>> 32) <<< 32)) := by
    simp (disch := decide) only [m233,m232,m231,m230,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have p233_15 : m233.regs.get? .x15 = some (amount c.a.q) := by
    simp (disch := decide) only [m233,m232,m231,m230,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex233 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 233 m233) _ (.Regidx 17) (.Regidx 15) (.Regidx 17) .OR (((c.a.q.high >>> 32) <<< 32)) (amount c.a.q)
    (reg17 _ _ ((prepare_read (by decide)).trans p233_17)) (reg15 _ _ ((prepare_read (by decide)).trans p233_15)) (put17 _ _)
  let m234 := advanceRegister c.base 233 m233 .x17 ((((c.a.q.high >>> 32) <<< 32) ||| amount c.a.q))
  obtain ⟨h233,l234⟩ := l233.writeReg (j:=234) e .x17 ((((c.a.q.high >>> 32) <<< 32) ||| amount c.a.q)) rfl (by decide) rfl ex233
  have r233 : Recorded c (event c.base 233) m233 m234 := h233.recorded rfl
  have p234_14 : m234.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m234,m233,m232,m231,m230,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have p234_17 : m234.regs.get? .x17 = some ((((c.a.q.high >>> 32) <<< 32) ||| amount c.a.q)) := by
    simp (disch := decide) only [m234,m233,m232,m231,m230,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ok234 : c.writable (c.a.connection+1512) := (.inr (.field (i:=1512) (by decide)))
  let m235 := storeAdvanced p c.base 234 m234 (c.a.connection+1512) ((((c.a.q.high >>> 32) <<< 32) ||| amount c.a.q))
  obtain ⟨h234,l235⟩ := l234.store (j:=235) (ptr:=c.a.connection) (a:=c.a.connection+1512) (word:=(((c.a.q.high >>> 32) <<< 32) ||| amount c.a.q)) e
    (.Regidx 17) (.Regidx 14) 1512 rfl ok234 (e.writeAligned _ ok234) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p234_14)) (reg17 _ _ ((prepare_read (by decide)).trans p234_17)) rfl
  have r234 : Recorded c (event c.base 234 (some (c.a.connection+1512,8))) m234 m235 := by
    apply h234.recorded
    change event c.base 234 ((m234.regs.get? .x14).map fun a => (a+1512#64,8)) = _
    rw [p234_14]; rfl
  have fr231 : Same c p s m231 := Same.advance h.frame c.base 230 .x17 (c.a.q.high)
  have fr232 : Same c p s m232 := Same.advance fr231 c.base 231 .x17 ((c.a.q.high >>> 32))
  have fr233 : Same c p s m233 := Same.advance fr232 c.base 232 .x17 (((c.a.q.high >>> 32) <<< 32))
  have fr234 : Same c p s m234 := Same.advance fr233 c.base 233 .x17 ((((c.a.q.high >>> 32) <<< 32) ||| amount c.a.q))
  have fr235 : Same c p s m235 := store_frame e fr234 ok234
  have mem : view p m235 = ((view p t).write64 (c.a.connection+1512) ((((c.a.q.high >>> 32) <<< 32) ||| amount c.a.q))) := by
    simp only [m235,m234,m233,m232,m231,m230,kept_view,store_view e]
  have saved : Slots c s (view p m235) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1512) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1512) (by decide)) hx))))]
  refine ⟨m235,(r230 (r231 (r232 (r233 (r234 (.done _)))))),⟨⟨l235.stable,fr235,saved⟩,l235.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m235,m234,m233,m232,m231,m230,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


theorem ping3 (e : Boundary c p s)
    (h : At c p s t (c.base+944))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (amount c.a.q))
    (in6 : t.regs.get? .x16 = some (c.a.q.count))
    (fit1512 : ∀ y, covers (c.a.connection+1512) 8 y → covers c.a.state c.a.extent y)
    (val235 : (view p t).read64 (c.a.connection+1512) = c.a.q.high) :
    ∃ u, Segment c.base c.caller t (ping3Events c) u ∧ At c p s u (c.base+968) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1512) ((((c.a.q.high <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some (c.a.q.count) := by
  let m236 := t
  have l236 : Live c p s m236 236 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p236_14 : m236.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m236,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ok236 : c.access (c.a.connection+1512) 8 := ⟨rfl,(.inr (.stateWord fit1512))⟩
  have value236 : loadWord p m236 (c.a.connection+1512) = c.a.q.high := by
    rw [readView]
    simp only [m236,kept_view,store_view e]
    exact val235
  let m237 := advanceRegister c.base 236 m236 .x17 (c.a.q.high)
  obtain ⟨h236,l237⟩ := l236.load (j:=237) (ptr:=c.a.connection) (a:=c.a.connection+1512) (word:=c.a.q.high) e
    (.Regidx 14) (.Regidx 17) 1512 .x17 id rfl ok236 (e.readAligned _ _ ok236) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p236_14)) value236 put17 rfl (by decide) rfl
  have r236 : Recorded c (event c.base 236 (some (c.a.connection+1512,8))) m236 m237 := by
    apply h236.recorded
    change event c.base 236 ((m236.regs.get? .x14).map fun a => (a+1512#64,8)) = _
    rw [p236_14]; rfl
  have p237_17 : m237.regs.get? .x17 = some (c.a.q.high) := by
    simp (disch := decide) only [m237,m236,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex237 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 237 m237) _ (.Regidx 17) (.Regidx 17) .SLLI (c.a.q.high) 32
    (reg17 _ _ ((prepare_read (by decide)).trans p237_17)) (put17 _ _)
  let m238 := advanceRegister c.base 237 m237 .x17 ((c.a.q.high <<< 32))
  obtain ⟨h237,l238⟩ := l237.writeReg (j:=238) e .x17 ((c.a.q.high <<< 32)) rfl (by decide) rfl ex237
  have r237 : Recorded c (event c.base 237) m237 m238 := h237.recorded rfl
  have p238_17 : m238.regs.get? .x17 = some ((c.a.q.high <<< 32)) := by
    simp (disch := decide) only [m238,m237,m236,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex238 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 238 m238) _ (.Regidx 17) (.Regidx 17) .SRLI ((c.a.q.high <<< 32)) 32
    (reg17 _ _ ((prepare_read (by decide)).trans p238_17)) (put17 _ _)
  let m239 := advanceRegister c.base 238 m238 .x17 (((c.a.q.high <<< 32) >>> 32))
  obtain ⟨h238,l239⟩ := l238.writeReg (j:=239) e .x17 (((c.a.q.high <<< 32) >>> 32)) rfl (by decide) rfl ex238
  have r238 : Recorded c (event c.base 238) m238 m239 := h238.recorded rfl
  have p239_15 : m239.regs.get? .x15 = some (amount c.a.q) := by
    simp (disch := decide) only [m239,m238,m237,m236,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex239 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 239 m239) _ (.Regidx 15) (.Regidx 15) .SLLI (amount c.a.q) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p239_15)) (put15 _ _)
  let m240 := advanceRegister c.base 239 m239 .x15 ((amount c.a.q <<< 32))
  obtain ⟨h239,l240⟩ := l239.writeReg (j:=240) e .x15 ((amount c.a.q <<< 32)) rfl (by decide) rfl ex239
  have r239 : Recorded c (event c.base 239) m239 m240 := h239.recorded rfl
  have p240_17 : m240.regs.get? .x17 = some (((c.a.q.high <<< 32) >>> 32)) := by
    simp (disch := decide) only [m240,m239,m238,m237,m236,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have p240_15 : m240.regs.get? .x15 = some ((amount c.a.q <<< 32)) := by
    simp (disch := decide) only [m240,m239,m238,m237,m236,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ex240 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 240 m240) _ (.Regidx 17) (.Regidx 15) (.Regidx 17) .OR (((c.a.q.high <<< 32) >>> 32)) ((amount c.a.q <<< 32))
    (reg17 _ _ ((prepare_read (by decide)).trans p240_17)) (reg15 _ _ ((prepare_read (by decide)).trans p240_15)) (put17 _ _)
  let m241 := advanceRegister c.base 240 m240 .x17 ((((c.a.q.high <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))
  obtain ⟨h240,l241⟩ := l240.writeReg (j:=241) e .x17 ((((c.a.q.high <<< 32) >>> 32) ||| (amount c.a.q <<< 32))) rfl (by decide) rfl ex240
  have r240 : Recorded c (event c.base 240) m240 m241 := h240.recorded rfl
  have p241_14 : m241.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m241,m240,m239,m238,m237,m236,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have p241_17 : m241.regs.get? .x17 = some ((((c.a.q.high <<< 32) >>> 32) ||| (amount c.a.q <<< 32))) := by
    simp (disch := decide) only [m241,m240,m239,m238,m237,m236,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]
  have ok241 : c.writable (c.a.connection+1512) := (.inr (.field (i:=1512) (by decide)))
  let m242 := storeAdvanced p c.base 241 m241 (c.a.connection+1512) ((((c.a.q.high <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))
  obtain ⟨h241,l242⟩ := l241.store (j:=242) (ptr:=c.a.connection) (a:=c.a.connection+1512) (word:=(((c.a.q.high <<< 32) >>> 32) ||| (amount c.a.q <<< 32))) e
    (.Regidx 17) (.Regidx 14) 1512 rfl ok241 (e.writeAligned _ ok241) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p241_14)) (reg17 _ _ ((prepare_read (by decide)).trans p241_17)) rfl
  have r241 : Recorded c (event c.base 241 (some (c.a.connection+1512,8))) m241 m242 := by
    apply h241.recorded
    change event c.base 241 ((m241.regs.get? .x14).map fun a => (a+1512#64,8)) = _
    rw [p241_14]; rfl
  have fr237 : Same c p s m237 := Same.advance h.frame c.base 236 .x17 (c.a.q.high)
  have fr238 : Same c p s m238 := Same.advance fr237 c.base 237 .x17 ((c.a.q.high <<< 32))
  have fr239 : Same c p s m239 := Same.advance fr238 c.base 238 .x17 (((c.a.q.high <<< 32) >>> 32))
  have fr240 : Same c p s m240 := Same.advance fr239 c.base 239 .x15 ((amount c.a.q <<< 32))
  have fr241 : Same c p s m241 := Same.advance fr240 c.base 240 .x17 ((((c.a.q.high <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))
  have fr242 : Same c p s m242 := store_frame e fr241 ok241
  have mem : view p m242 = ((view p t).write64 (c.a.connection+1512) ((((c.a.q.high <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))) := by
    simp only [m242,m241,m240,m239,m238,m237,m236,kept_view,store_view e]
  have saved : Slots c s (view p m242) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1512) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1512) (by decide)) hx))))]
  refine ⟨m242,(r236 (r237 (r238 (r239 (r240 (r241 (.done _))))))),⟨⟨l242.stable,fr242,saved⟩,l242.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m242,m241,m240,m239,m238,m237,m236,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5,in6]


theorem bumpCount (e : Boundary c p s)
    (h : At c p s t (c.base+968))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in6 : t.regs.get? .x16 = some (c.a.q.count)) :
    ∃ u, Segment c.base c.caller t (bumpCountEvents c) u ∧ At c p s u (c.base+976) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1496) ((c.a.q.count + 1))) := by
  let m242 := t
  have l242 : Live c p s m242 242 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p242_16 : m242.regs.get? .x16 = some (c.a.q.count) := by
    simp (disch := decide) only [m242,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ex242 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 242 m242) _ (.Regidx 16) (.Regidx 16) .ADDI (c.a.q.count) 1
    (reg16 _ _ ((prepare_read (by decide)).trans p242_16)) (put16 _ _)
  let m243 := advanceRegister c.base 242 m242 .x16 ((c.a.q.count + 1))
  obtain ⟨h242,l243⟩ := l242.writeReg (j:=243) e .x16 ((c.a.q.count + 1)) rfl (by decide) rfl ex242
  have r242 : Recorded c (event c.base 242) m242 m243 := h242.recorded rfl
  have p243_14 : m243.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m243,m242,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have p243_16 : m243.regs.get? .x16 = some ((c.a.q.count + 1)) := by
    simp (disch := decide) only [m243,m242,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]
  have ok243 : c.writable (c.a.connection+1496) := (.inr (.field (i:=1496) (by decide)))
  let m244 := storeAdvanced p c.base 243 m243 (c.a.connection+1496) ((c.a.q.count + 1))
  obtain ⟨h243,l244⟩ := l243.store (j:=244) (ptr:=c.a.connection) (a:=c.a.connection+1496) (word:=(c.a.q.count + 1)) e
    (.Regidx 16) (.Regidx 14) 1496 rfl ok243 (e.writeAligned _ ok243) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p243_14)) (reg16 _ _ ((prepare_read (by decide)).trans p243_16)) rfl
  have r243 : Recorded c (event c.base 243 (some (c.a.connection+1496,8))) m243 m244 := by
    apply h243.recorded
    change event c.base 243 ((m243.regs.get? .x14).map fun a => (a+1496#64,8)) = _
    rw [p243_14]; rfl
  have fr243 : Same c p s m243 := Same.advance h.frame c.base 242 .x16 ((c.a.q.count + 1))
  have fr244 : Same c p s m244 := store_frame e fr243 ok243
  have mem : view p m244 = ((view p t).write64 (c.a.connection+1496) ((c.a.q.count + 1))) := by
    simp only [m244,m243,m242,kept_view,store_view e]
  have saved : Slots c s (view p m244) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1496) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1496) (by decide)) hx))))]
  refine ⟨m244,(r242 (r243 (.done _))),⟨⟨l244.stable,fr244,saved⟩,l244.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m244,m243,m242,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in6]


end Libp2p.YamuxFrame.RISCV64
