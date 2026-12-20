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

theorem finValue (e : Boundary c p s)
    (h : At c p s t (c.base+340))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection)) :
    ∃ u, Segment c.base c.caller t (finValueEvents c) u ∧ At c p s u (c.base+344) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some ((4#64)) := by
  let m85 := t
  have l85 : Live c p s m85 85 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex85 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 85 m85) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 4
    rfl (put16 _ _)
  let m86 := advanceRegister c.base 85 m85 .x16 ((4#64))
  obtain ⟨h85,l86⟩ := l85.writeReg (j:=86) e .x16 ((4#64)) rfl (by decide) rfl ex85
  have r85 : Recorded c (event c.base 85) m85 m86 := h85.recorded rfl
  have fr86 : Same c p s m86 := Same.advance h.frame c.base 85 .x16 ((4#64))
  have mem : view p m86 = (view p t) := by
    simp only [m86,m85,kept_view,store_view e]
  have saved : Slots c s (view p m86) := by
    simp only [mem]
    exact h.saved
  refine ⟨m86,(r85 (.done _)),⟨⟨l86.stable,fr86,saved⟩,l86.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m86,m85,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in3,in4]


theorem rstValue (e : Boundary c p s)
    (h : At c p s t (c.base+348))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection)) :
    ∃ u, Segment c.base c.caller t (rstValueEvents c) u ∧ At c p s u (c.base+352) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some ((8#64)) := by
  let m87 := t
  have l87 : Live c p s m87 87 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex87 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 87 m87) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 8
    rfl (put16 _ _)
  let m88 := advanceRegister c.base 87 m87 .x16 ((8#64))
  obtain ⟨h87,l88⟩ := l87.writeReg (j:=88) e .x16 ((8#64)) rfl (by decide) rfl ex87
  have r87 : Recorded c (event c.base 87) m87 m88 := h87.recorded rfl
  have fr88 : Same c p s m88 := Same.advance h.frame c.base 87 .x16 ((8#64))
  have mem : view p m88 = (view p t) := by
    simp only [m88,m87,kept_view,store_view e]
  have saved : Slots c s (view p m88) := by
    simp only [mem]
    exact h.saved
  refine ⟨m88,(r87 (.done _)),⟨⟨l88.stable,fr88,saved⟩,l88.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m88,m87,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in3,in4]


theorem setSignal (e : Boundary c p s)
    (h : At c p s t (c.base+352))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in6 : t.regs.get? .x16 = some (y)) :
    ∃ u, Segment c.base c.caller t (setSignalEvents c) u ∧ At c p s u (c.base+356) ∧
      (view p u) = ((view p t).write64 (c.a.connection+1480) (y)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  let m88 := t
  have l88 : Live c p s m88 88 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p88_14 : m88.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in3,in4,in6]
  have p88_16 : m88.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in3,in4,in6]
  have ok88 : c.writable (c.a.connection+1480) := (.inr (.field (i:=1480) (by decide)))
  let m89 := storeAdvanced p c.base 88 m88 (c.a.connection+1480) (y)
  obtain ⟨h88,l89⟩ := l88.store (j:=89) (ptr:=c.a.connection) (a:=c.a.connection+1480) (word:=y) e
    (.Regidx 16) (.Regidx 14) 1480 rfl ok88 (e.writeAligned _ ok88) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p88_14)) (reg16 _ _ ((prepare_read (by decide)).trans p88_16)) rfl
  have r88 : Recorded c (event c.base 88 (some (c.a.connection+1480,8))) m88 m89 := by
    apply h88.recorded
    change event c.base 88 ((m88.regs.get? .x14).map fun a => (a+1480#64,8)) = _
    rw [p88_14]; rfl
  have fr89 : Same c p s m89 := store_frame e h.frame ok88
  have mem : view p m89 = ((view p t).write64 (c.a.connection+1480) (y)) := by
    simp only [m89,m88,kept_view,store_view e]
  have saved : Slots c s (view p m89) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1480) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1480) (by decide)) hx))))]
  refine ⟨m89,(r88 (.done _)),⟨⟨l89.stable,fr89,saved⟩,l89.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m89,m88,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in3,in4,in6]


theorem signalLength (e : Boundary c p s)
    (h : At c p s t (c.base+356))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val88 : (view p t).read64 (c.a.input+16) = c.a.q.length) :
    ∃ u, Segment c.base c.caller t (signalLengthEvents c) u ∧ At c p s u (c.base+360) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x16 = some (c.a.q.length) := by
  let m89 := t
  have l89 : Live c p s m89 89 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p89_11 : m89.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in3,in4]
  have ok89 : c.access (c.a.input+16) 8 := ⟨rfl,(.inr .length)⟩
  have value89 : loadWord p m89 (c.a.input+16) = c.a.q.length := by
    rw [readView]
    simp only [m89,kept_view,store_view e]
    exact val88
  let m90 := advanceRegister c.base 89 m89 .x16 (c.a.q.length)
  obtain ⟨h89,l90⟩ := l89.load (j:=90) (ptr:=c.a.input) (a:=c.a.input+16) (word:=c.a.q.length) e
    (.Regidx 11) (.Regidx 16) 16 .x16 id rfl ok89 (e.readAligned _ _ ok89) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p89_11)) value89 put16 rfl (by decide) rfl
  have r89 : Recorded c (event c.base 89 (some (c.a.input+16,8))) m89 m90 := by
    apply h89.recorded
    change event c.base 89 ((m89.regs.get? .x11).map fun a => (a+16#64,8)) = _
    rw [p89_11]; rfl
  have fr90 : Same c p s m90 := Same.advance h.frame c.base 89 .x16 (c.a.q.length)
  have mem : view p m90 = (view p t) := by
    simp only [m90,m89,kept_view,store_view e]
  have saved : Slots c s (view p m90) := by
    simp only [mem]
    exact h.saved
  refine ⟨m90,(r89 (.done _)),⟨⟨l90.stable,fr90,saved⟩,l90.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1,in3,in4]


theorem finishArgs (e : Boundary c p s)
    (h : At c p s t (c.base+700))
    (in0 : t.regs.get? .x10 = some (c.a.state)) :
    ∃ u, Segment c.base c.caller t (finishArgsEvents c) u ∧ At c p s u (c.base+708) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+64) ∧
      u.regs.get? .x12 = some (c.a.actions) := by
  let m175 := t
  have l175 : Live c p s m175 175 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p175_2 : m175.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m175,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex175 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 175 m175) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p175_2)) (put11 _ _)
  let m176 := advanceRegister c.base 175 m175 .x11 (c.frame+64)
  obtain ⟨h175,l176⟩ := l175.writeReg (j:=176) e .x11 (c.frame+64) rfl (by decide) rfl ex175
  have r175 : Recorded c (event c.base 175) m175 m176 := h175.recorded rfl
  have p176_2 : m176.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m176,m175,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok176 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value176 : loadWord p m176 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m176,m175,kept_view,store_view e]
    exact h.saved.actions
  let m177 := advanceRegister c.base 176 m176 .x12 (c.a.actions)
  obtain ⟨h176,l177⟩ := l176.load (j:=177) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok176 (e.readAligned _ _ ok176) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p176_2)) value176 put12 rfl (by decide) rfl
  have r176 : Recorded c (event c.base 176 (some (c.frame+24,8))) m176 m177 := by
    apply h176.recorded
    change event c.base 176 ((m176.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p176_2]; rfl
  have fr176 : Same c p s m176 := Same.advance h.frame c.base 175 .x11 (c.frame+64)
  have fr177 : Same c p s m177 := Same.advance fr176 c.base 176 .x12 (c.a.actions)
  have mem : view p m177 = (view p t) := by
    simp only [m177,m176,m175,kept_view,store_view e]
  have saved : Slots c s (view p m177) := by
    simp only [mem]
    exact h.saved
  refine ⟨m177,(r175 (r176 (.done _))),⟨⟨l177.stable,fr177,saved⟩,l177.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m177,m176,m175,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


theorem failureArgs (e : Boundary c p s)
    (h : At c p s t (c.base+716)) :
    ∃ u, Segment c.base c.caller t (failureArgsEvents c) u ∧ At c p s u (c.base+732) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x12 = some (c.a.actions) ∧
      u.regs.get? .x13 = some (c.a.now) := by
  let m179 := t
  have l179 : Live c p s m179 179 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p179_2 : m179.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m179,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok179 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value179 : loadWord p m179 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m179,kept_view,store_view e]
    exact h.saved.state
  let m180 := advanceRegister c.base 179 m179 .x10 (c.a.state)
  obtain ⟨h179,l180⟩ := l179.load (j:=180) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok179 (e.readAligned _ _ ok179) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p179_2)) value179 put10 rfl (by decide) rfl
  have r179 : Recorded c (event c.base 179 (some (c.frame+16,8))) m179 m180 := by
    apply h179.recorded
    change event c.base 179 ((m179.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p179_2]; rfl
  have p180_2 : m180.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m180,m179,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok180 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value180 : loadWord p m180 (c.frame+56) = c.a.input := by
    rw [readView]
    simp only [m180,m179,kept_view,store_view e]
    exact h.saved.input
  let m181 := advanceRegister c.base 180 m180 .x11 (c.a.input)
  obtain ⟨h180,l181⟩ := l180.load (j:=181) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 11) 56 .x11 id rfl ok180 (e.readAligned _ _ ok180) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p180_2)) value180 put11 rfl (by decide) rfl
  have r180 : Recorded c (event c.base 180 (some (c.frame+56,8))) m180 m181 := by
    apply h180.recorded
    change event c.base 180 ((m180.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p180_2]; rfl
  have p181_2 : m181.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m181,m180,m179,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok181 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value181 : loadWord p m181 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m181,m180,m179,kept_view,store_view e]
    exact h.saved.actions
  let m182 := advanceRegister c.base 181 m181 .x12 (c.a.actions)
  obtain ⟨h181,l182⟩ := l181.load (j:=182) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok181 (e.readAligned _ _ ok181) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p181_2)) value181 put12 rfl (by decide) rfl
  have r181 : Recorded c (event c.base 181 (some (c.frame+24,8))) m181 m182 := by
    apply h181.recorded
    change event c.base 181 ((m181.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p181_2]; rfl
  have p182_2 : m182.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m182,m181,m180,m179,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok182 : c.access (c.frame+32) 8 := ⟨rfl,(.inl ⟨32,by decide,by decide,by decide,rfl⟩)⟩
  have value182 : loadWord p m182 (c.frame+32) = c.a.now := by
    rw [readView]
    simp only [m182,m181,m180,m179,kept_view,store_view e]
    exact h.saved.time
  let m183 := advanceRegister c.base 182 m182 .x13 (c.a.now)
  obtain ⟨h182,l183⟩ := l182.load (j:=183) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.now) e
    (.Regidx 2) (.Regidx 13) 32 .x13 id rfl ok182 (e.readAligned _ _ ok182) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p182_2)) value182 put13 rfl (by decide) rfl
  have r182 : Recorded c (event c.base 182 (some (c.frame+32,8))) m182 m183 := by
    apply h182.recorded
    change event c.base 182 ((m182.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p182_2]; rfl
  have fr180 : Same c p s m180 := Same.advance h.frame c.base 179 .x10 (c.a.state)
  have fr181 : Same c p s m181 := Same.advance fr180 c.base 180 .x11 (c.a.input)
  have fr182 : Same c p s m182 := Same.advance fr181 c.base 181 .x12 (c.a.actions)
  have fr183 : Same c p s m183 := Same.advance fr182 c.base 182 .x13 (c.a.now)
  have mem : view p m183 = (view p t) := by
    simp only [m183,m182,m181,m180,m179,kept_view,store_view e]
  have saved : Slots c s (view p m183) := by
    simp only [mem]
    exact h.saved
  refine ⟨m183,(r179 (r180 (r181 (r182 (.done _))))),⟨⟨l183.stable,fr183,saved⟩,l183.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m183,m182,m181,m180,m179,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.MplexFrame.RISCV64
