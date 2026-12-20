import Models.RpcMsgRISCV64ExtraEvents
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

theorem eraseFirst (e : Boundary c p s)
    (h : At c p s t (c.base+836))
    (in4 : t.regs.get? .x14 = some (x))
    (fit210 : c.a.editWord (x+48))
    (fit211 : c.a.editWord (x+56))
    (fit212 : c.a.editWord (x+64)) :
    ∃ u, Segment c.base c.caller t (eraseFirstEvents c x) u ∧ At c p s u (c.base+852) ∧
      (view p u) = ((((view p t).write64 (x+48) ((0#64))).write64 (x+56) ((0#64))).write64 (x+64) ((0#64))) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some ((0#64)) := by
  let m209 := t
  have l209 : Live c p s m209 209 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex209 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 209 m209) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 0
    rfl (put15 _ _)
  have same209 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same209] at ex209
  let m210 := advanceRegister c.base 209 m209 .x15 ((0#64))
  obtain ⟨h209,l210⟩ := l209.writeReg (j:=210) e .x15 ((0#64)) rfl (by decide) rfl ex209
  have r209 : Recorded c (event c.base 209) m209 m210 := h209.recorded rfl
  have p210_14 : m210.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m210,m209,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p210_15 : m210.regs.get? .x15 = some ((0#64)) := by
    simp (disch := decide) only [m210,m209,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok210 : c.writable (x+48) := (.inr fit210)
  let m211 := storeAdvanced p c.base 210 m210 (x+48) ((0#64))
  obtain ⟨h210,l211⟩ := l210.store (j:=211) (ptr:=x) (a:=x+48) (word:=(0#64)) e
    (.Regidx 15) (.Regidx 14) 48 rfl ok210 (e.writeAligned _ ok210) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p210_14)) (reg15 _ _ ((prepare_read (by decide)).trans p210_15)) rfl
  have r210 : Recorded c (event c.base 210 (some (x+48,8))) m210 m211 := by
    apply h210.recorded
    change event c.base 210 ((m210.regs.get? .x14).map fun a => (a+48#64,8)) = _
    rw [p210_14]; rfl
  have p211_14 : m211.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m211,m210,m209,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p211_15 : m211.regs.get? .x15 = some ((0#64)) := by
    simp (disch := decide) only [m211,m210,m209,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok211 : c.writable (x+56) := (.inr fit211)
  let m212 := storeAdvanced p c.base 211 m211 (x+56) ((0#64))
  obtain ⟨h211,l212⟩ := l211.store (j:=212) (ptr:=x) (a:=x+56) (word:=(0#64)) e
    (.Regidx 15) (.Regidx 14) 56 rfl ok211 (e.writeAligned _ ok211) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p211_14)) (reg15 _ _ ((prepare_read (by decide)).trans p211_15)) rfl
  have r211 : Recorded c (event c.base 211 (some (x+56,8))) m211 m212 := by
    apply h211.recorded
    change event c.base 211 ((m211.regs.get? .x14).map fun a => (a+56#64,8)) = _
    rw [p211_14]; rfl
  have p212_14 : m212.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m212,m211,m210,m209,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p212_15 : m212.regs.get? .x15 = some ((0#64)) := by
    simp (disch := decide) only [m212,m211,m210,m209,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok212 : c.writable (x+64) := (.inr fit212)
  let m213 := storeAdvanced p c.base 212 m212 (x+64) ((0#64))
  obtain ⟨h212,l213⟩ := l212.store (j:=213) (ptr:=x) (a:=x+64) (word:=(0#64)) e
    (.Regidx 15) (.Regidx 14) 64 rfl ok212 (e.writeAligned _ ok212) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p212_14)) (reg15 _ _ ((prepare_read (by decide)).trans p212_15)) rfl
  have r212 : Recorded c (event c.base 212 (some (x+64,8))) m212 m213 := by
    apply h212.recorded
    change event c.base 212 ((m212.regs.get? .x14).map fun a => (a+64#64,8)) = _
    rw [p212_14]; rfl
  have fr210 : Same c p s m210 := Same.advance h.frame c.base 209 .x15 ((0#64))
  have fr211 : Same c p s m211 := store_frame e fr210 ok210
  have fr212 : Same c p s m212 := store_frame e fr211 ok211
  have fr213 : Same c p s m213 := store_frame e fr212 ok212
  have mem : view p m213 = ((((view p t).write64 (x+48) ((0#64))).write64 (x+56) ((0#64))).write64 (x+64) ((0#64))) := by
    simp only [m213,m212,m211,m210,m209,kept_view,store_view e]
  have saved : Slots c s (view p m213) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+64) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit212 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+56) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit211 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit210 y hx))))]
  refine ⟨m213,(r209 (r210 (r211 (r212 (.done _))))),⟨⟨l213.stable,fr213,saved⟩,l213.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m213,m212,m211,m210,m209,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem eraseLast (e : Boundary c p s)
    (h : At c p s t (c.base+852))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (0#64))
    (fit213 : c.a.editWord (x+72))
    (fit214 : c.a.editWord (x+80))
    (fit215 : c.a.editWord (x+88)) :
    ∃ u, Segment c.base c.caller t (eraseLastEvents c x) u ∧ At c p s u (c.base+864) ∧
      (view p u) = ((((view p t).write64 (x+72) (0#64)).write64 (x+80) (0#64)).write64 (x+88) (0#64)) := by
  let m213 := t
  have l213 : Live c p s m213 213 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p213_14 : m213.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m213,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have p213_15 : m213.regs.get? .x15 = some (0#64) := by
    simp (disch := decide) only [m213,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have ok213 : c.writable (x+72) := (.inr fit213)
  let m214 := storeAdvanced p c.base 213 m213 (x+72) (0#64)
  obtain ⟨h213,l214⟩ := l213.store (j:=214) (ptr:=x) (a:=x+72) (word:=0#64) e
    (.Regidx 15) (.Regidx 14) 72 rfl ok213 (e.writeAligned _ ok213) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p213_14)) (reg15 _ _ ((prepare_read (by decide)).trans p213_15)) rfl
  have r213 : Recorded c (event c.base 213 (some (x+72,8))) m213 m214 := by
    apply h213.recorded
    change event c.base 213 ((m213.regs.get? .x14).map fun a => (a+72#64,8)) = _
    rw [p213_14]; rfl
  have p214_14 : m214.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m214,m213,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have p214_15 : m214.regs.get? .x15 = some (0#64) := by
    simp (disch := decide) only [m214,m213,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have ok214 : c.writable (x+80) := (.inr fit214)
  let m215 := storeAdvanced p c.base 214 m214 (x+80) (0#64)
  obtain ⟨h214,l215⟩ := l214.store (j:=215) (ptr:=x) (a:=x+80) (word:=0#64) e
    (.Regidx 15) (.Regidx 14) 80 rfl ok214 (e.writeAligned _ ok214) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p214_14)) (reg15 _ _ ((prepare_read (by decide)).trans p214_15)) rfl
  have r214 : Recorded c (event c.base 214 (some (x+80,8))) m214 m215 := by
    apply h214.recorded
    change event c.base 214 ((m214.regs.get? .x14).map fun a => (a+80#64,8)) = _
    rw [p214_14]; rfl
  have p215_14 : m215.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m215,m214,m213,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have p215_15 : m215.regs.get? .x15 = some (0#64) := by
    simp (disch := decide) only [m215,m214,m213,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]
  have ok215 : c.writable (x+88) := (.inr fit215)
  let m216 := storeAdvanced p c.base 215 m215 (x+88) (0#64)
  obtain ⟨h215,l216⟩ := l215.store (j:=216) (ptr:=x) (a:=x+88) (word:=0#64) e
    (.Regidx 15) (.Regidx 14) 88 rfl ok215 (e.writeAligned _ ok215) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p215_14)) (reg15 _ _ ((prepare_read (by decide)).trans p215_15)) rfl
  have r215 : Recorded c (event c.base 215 (some (x+88,8))) m215 m216 := by
    apply h215.recorded
    change event c.base 215 ((m215.regs.get? .x14).map fun a => (a+88#64,8)) = _
    rw [p215_14]; rfl
  have fr214 : Same c p s m214 := store_frame e h.frame ok213
  have fr215 : Same c p s m215 := store_frame e fr214 ok214
  have fr216 : Same c p s m216 := store_frame e fr215 ok215
  have mem : view p m216 = ((((view p t).write64 (x+72) (0#64)).write64 (x+80) (0#64)).write64 (x+88) (0#64)) := by
    simp only [m216,m215,m214,m213,kept_view,store_view e]
  have saved : Slots c s (view p m216) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit215 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+80) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit214 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit213 y hx))))]
  refine ⟨m216,(r213 (r214 (r215 (.done _)))),⟨⟨l216.stable,fr216,saved⟩,l216.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m216,m215,m214,m213,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4,in5]


theorem updateCount (e : Boundary c p s)
    (h : At c p s t (c.base+864))
    (val207 : (view p t).read64 (c.frame+496) = x)
    (fit218 : c.a.editWord (c.a.actions+16)) :
    ∃ u, Segment c.base c.caller t (updateCountEvents c) u ∧ At c p s u (c.base+876) ∧
      (view p u) = ((view p t).write64 (c.a.actions+16) (x)) := by
  let m216 := t
  have l216 : Live c p s m216 216 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p216_2 : m216.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m216,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok216 : c.access (c.frame+32) 8 := ⟨rfl,(.inl ⟨32,by decide,by decide,by decide,rfl⟩)⟩
  have value216 : loadWord p m216 (c.frame+32) = c.a.actions := by
    rw [readView]
    simp only [m216,kept_view,store_view e]
    exact h.saved.actions
  let m217 := advanceRegister c.base 216 m216 .x11 (c.a.actions)
  obtain ⟨h216,l217⟩ := l216.load (j:=217) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 11) 32 .x11 id rfl ok216 (e.readAligned _ _ ok216) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p216_2)) value216 put11 rfl (by decide) rfl
  have r216 : Recorded c (event c.base 216 (some (c.frame+32,8))) m216 m217 := by
    apply h216.recorded
    change event c.base 216 ((m216.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p216_2]; rfl
  have p217_2 : m217.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m217,m216,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok217 : c.access (c.frame+496) 8 := ⟨rfl,(.inl ⟨496,by decide,by decide,by decide,rfl⟩)⟩
  have value217 : loadWord p m217 (c.frame+496) = x := by
    rw [readView]
    simp only [m217,m216,kept_view,store_view e]
    exact val207
  let m218 := advanceRegister c.base 217 m217 .x15 (x)
  obtain ⟨h217,l218⟩ := l217.load (j:=218) (ptr:=c.frame) (a:=c.frame+496) (word:=x) e
    (.Regidx 2) (.Regidx 15) 496 .x15 id rfl ok217 (e.readAligned _ _ ok217) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p217_2)) value217 put15 rfl (by decide) rfl
  have r217 : Recorded c (event c.base 217 (some (c.frame+496,8))) m217 m218 := by
    apply h217.recorded
    change event c.base 217 ((m217.regs.get? .x2).map fun a => (a+496#64,8)) = _
    rw [p217_2]; rfl
  have p218_11 : m218.regs.get? .x11 = some (c.a.actions) := by
    simp (disch := decide) only [m218,m217,m216,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p218_15 : m218.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m218,m217,m216,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok218 : c.writable (c.a.actions+16) := (.inr fit218)
  let m219 := storeAdvanced p c.base 218 m218 (c.a.actions+16) (x)
  obtain ⟨h218,l219⟩ := l218.store (j:=219) (ptr:=c.a.actions) (a:=c.a.actions+16) (word:=x) e
    (.Regidx 15) (.Regidx 11) 16 rfl ok218 (e.writeAligned _ ok218) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p218_11)) (reg15 _ _ ((prepare_read (by decide)).trans p218_15)) rfl
  have r218 : Recorded c (event c.base 218 (some (c.a.actions+16,8))) m218 m219 := by
    apply h218.recorded
    change event c.base 218 ((m218.regs.get? .x11).map fun a => (a+16#64,8)) = _
    rw [p218_11]; rfl
  have fr217 : Same c p s m217 := Same.advance h.frame c.base 216 .x11 (c.a.actions)
  have fr218 : Same c p s m218 := Same.advance fr217 c.base 217 .x15 (x)
  have fr219 : Same c p s m219 := store_frame e fr218 ok218
  have mem : view p m219 = ((view p t).write64 (c.a.actions+16) (x)) := by
    simp only [m219,m218,m217,m216,kept_view,store_view e]
  have saved : Slots c s (view p m219) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.actions+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit218 y hx))))]
  refine ⟨m219,(r216 (r217 (r218 (.done _)))),⟨⟨l219.stable,fr219,saved⟩,l219.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m219,m218,m217,m216,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcMsg.RISCV64
