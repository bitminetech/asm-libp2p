import Models.ConnTeardownRISCV64Events
import Proofs.ConnTeardownRISCV64Scratch
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem peerValue (e : Boundary c p s)
    (h : At c p s t (c.base+360))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val88 : (view p t).read64 (c.a.connection+16) = c.a.q.peer) :
    ∃ u, Segment c.base c.caller t (peerValueEvents c) u ∧ At c p s u (c.base+364) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.q.peer) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  let m90 := t
  have l90 : Live c p s m90 90 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p90_14 : m90.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ok90 : c.access (c.a.connection+16) 8 := ⟨rfl,(.inr (.connField 16 (by decide) (by decide)))⟩
  have value90 : loadWord p m90 (c.a.connection+16) = c.a.q.peer := by
    rw [readView]
    simp only [m90,kept_view,store_view e]
    exact val88
  let m91 := advanceRegister c.base 90 m90 .x13 (c.a.q.peer)
  obtain ⟨h90,l91⟩ := l90.load (j:=91) (ptr:=c.a.connection) (a:=c.a.connection+16) (word:=c.a.q.peer) e
    (.Regidx 14) (.Regidx 13) 16 .x13 id rfl ok90 (e.readAligned _ _ ok90) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p90_14)) value90 put13 rfl (by decide) rfl
  have r90 : Recorded c (event c.base 90 (some (c.a.connection+16,8))) m90 m91 := by
    apply h90.recorded
    change event c.base 90 ((m90.regs.get? .x14).map fun a => (a+16#64,8)) = _
    rw [p90_14]; rfl
  have fr91 : Same c p s m91 := Same.advance h.frame c.base 90 .x13 (c.a.q.peer)
  have mem : view p m91 = (view p t) := by
    simp only [m91,m90,kept_view,store_view e]
  have saved : Slots c s (view p m91) := by
    simp only [mem]
    exact h.saved
  refine ⟨m91,(r90 (.done _)),⟨⟨l91.stable,fr91,saved⟩,l91.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m91,m90,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]

theorem detach (e : Boundary c p s)
    (h : At c p s t (c.base+372))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.q.peer))
    (in4 : t.regs.get? .x14 = some (c.a.connection)) :
    ∃ u, Segment c.base c.caller t (detachEvents c) u ∧ At c p s u (c.base+380) ∧
      (view p u) = ((view p t).write64 (c.a.connection+16) ((-1#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.q.peer) := by
  let m93 := t
  have l93 : Live c p s m93 93 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex93 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 93 m93) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 4095
    rfl (put15 _ _)
  let m94 := advanceRegister c.base 93 m93 .x15 ((-1#64))
  obtain ⟨h93,l94⟩ := l93.writeReg (j:=94) e .x15 ((-1#64)) rfl (by decide) rfl ex93
  have r93 : Recorded c (event c.base 93) m93 m94 := h93.recorded rfl
  have p94_14 : m94.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m94,m93,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p94_15 : m94.regs.get? .x15 = some ((-1#64)) := by
    simp (disch := decide) only [m94,m93,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok94 : c.writable (c.a.connection+16) := (.inr (.connField 16 (by decide) (by decide)))
  let m95 := storeAdvanced p c.base 94 m94 (c.a.connection+16) ((-1#64))
  obtain ⟨h94,l95⟩ := l94.store (j:=95) (ptr:=c.a.connection) (a:=c.a.connection+16) (word:=(-1#64)) e
    (.Regidx 15) (.Regidx 14) 16 rfl ok94 (e.writeAligned _ ok94) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p94_14)) (reg15 _ _ ((prepare_read (by decide)).trans p94_15)) rfl
  have r94 : Recorded c (event c.base 94 (some (c.a.connection+16,8))) m94 m95 := by
    apply h94.recorded
    change event c.base 94 ((m94.regs.get? .x14).map fun a => (a+16#64,8)) = _
    rw [p94_14]; rfl
  have fr94 : Same c p s m94 := Same.advance h.frame c.base 93 .x15 ((-1#64))
  have fr95 : Same c p s m95 := store_frame e fr94 ok94
  have mem : view p m95 = ((view p t).write64 (c.a.connection+16) ((-1#64))) := by
    simp only [m95,m94,m93,kept_view,store_view e]
  have saved : Slots c s (view p m95) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.connField 16 (by decide) (by decide)) ((-1#64)))
  refine ⟨m95,(r93 (r94 (.done _))),⟨⟨l95.stable,fr95,saved⟩,l95.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m95,m94,m93,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]

theorem query (e : Boundary c p s)
    (h : At c p s t (c.base+380))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.q.peer)) :
    ∃ u, Segment c.base c.caller t (queryEvents c) u ∧ At c p s u (c.base+392) ∧
      (view p u) = (((view p t).write64 (c.frame+64) (c.a.q.peer)).write64 (c.frame+72) (word (conn c.a.q))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.q.peer) ∧
      u.regs.get? .x16 = some (word (conn c.a.q)) := by
  let m95 := t
  have l95 : Live c p s m95 95 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p95_2 : m95.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m95,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p95_13 : m95.regs.get? .x13 = some (c.a.q.peer) := by
    simp (disch := decide) only [m95,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok95 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m96 := storeAdvanced p c.base 95 m95 (c.frame+64) (c.a.q.peer)
  obtain ⟨h95,l96⟩ := l95.store (j:=96) (ptr:=c.frame) (a:=c.frame+64) (word:=c.a.q.peer) e
    (.Regidx 13) (.Regidx 2) 64 rfl ok95 (e.writeAligned _ ok95) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p95_2)) (reg13 _ _ ((prepare_read (by decide)).trans p95_13)) rfl
  have r95 : Recorded c (event c.base 95 (some (c.frame+64,8))) m95 m96 := by
    apply h95.recorded
    change event c.base 95 ((m95.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p95_2]; rfl
  have p96_2 : m96.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m96,m95,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok96 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value96 : loadWord p m96 (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    simp only [m96,m95,kept_view,store_view e]
    rw [savedWord e _ (c.frame+64) (c.frame+48) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.offset
  let m97 := advanceRegister c.base 96 m96 .x16 (word (conn c.a.q))
  obtain ⟨h96,l97⟩ := l96.load (j:=97) (ptr:=c.frame) (a:=c.frame+48) (word:=word (conn c.a.q)) e
    (.Regidx 2) (.Regidx 16) 48 .x16 id rfl ok96 (e.readAligned _ _ ok96) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p96_2)) value96 put16 rfl (by decide) rfl
  have r96 : Recorded c (event c.base 96 (some (c.frame+48,8))) m96 m97 := by
    apply h96.recorded
    change event c.base 96 ((m96.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p96_2]; rfl
  have p97_2 : m97.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m97,m96,m95,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have p97_16 : m97.regs.get? .x16 = some (word (conn c.a.q)) := by
    simp (disch := decide) only [m97,m96,m95,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]
  have ok97 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m98 := storeAdvanced p c.base 97 m97 (c.frame+72) (word (conn c.a.q))
  obtain ⟨h97,l98⟩ := l97.store (j:=98) (ptr:=c.frame) (a:=c.frame+72) (word:=word (conn c.a.q)) e
    (.Regidx 16) (.Regidx 2) 72 rfl ok97 (e.writeAligned _ ok97) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p97_2)) (reg16 _ _ ((prepare_read (by decide)).trans p97_16)) rfl
  have r97 : Recorded c (event c.base 97 (some (c.frame+72,8))) m97 m98 := by
    apply h97.recorded
    change event c.base 97 ((m97.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p97_2]; rfl
  have fr96 : Same c p s m96 := store_frame e h.frame ok95
  have fr97 : Same c p s m97 := Same.advance fr96 c.base 96 .x16 (word (conn c.a.q))
  have fr98 : Same c p s m98 := store_frame e fr97 ok97
  have mem : view p m98 = (((view p t).write64 (c.frame+64) (c.a.q.peer)).write64 (c.frame+72) (word (conn c.a.q))) := by
    simp only [m98,m97,m96,m95,kept_view,store_view e]
  have saved : Slots c s (view p m98) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (c.a.q.peer)) 72 (by decide) (by decide) (by decide) (word (conn c.a.q)))
  refine ⟨m98,(r95 (r96 (r97 (.done _)))),⟨⟨l98.stable,fr98,saved⟩,l98.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m98,m97,m96,m95,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3]

theorem seekArgs (e : Boundary c p s)
    (h : At c p s t (c.base+440))
    (in0 : t.regs.get? .x10 = some (c.a.state)) :
    ∃ u, Segment c.base c.caller t (seekArgsEvents c) u ∧ At c p s u (c.base+448) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+64) ∧
      u.regs.get? .x12 = some (c.frame+80) := by
  let m110 := t
  have l110 : Live c p s m110 110 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p110_2 : m110.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex110 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 110 m110) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p110_2)) (put11 _ _)
  let m111 := advanceRegister c.base 110 m110 .x11 (c.frame+64)
  obtain ⟨h110,l111⟩ := l110.writeReg (j:=111) e .x11 (c.frame+64) rfl (by decide) rfl ex110
  have r110 : Recorded c (event c.base 110) m110 m111 := h110.recorded rfl
  have p111_2 : m111.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m111,m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex111 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 111 m111) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 80
    (read_x2 _ _ ((prepare_read (by decide)).trans p111_2)) (put12 _ _)
  let m112 := advanceRegister c.base 111 m111 .x12 (c.frame+80)
  obtain ⟨h111,l112⟩ := l111.writeReg (j:=112) e .x12 (c.frame+80) rfl (by decide) rfl ex111
  have r111 : Recorded c (event c.base 111) m111 m112 := h111.recorded rfl
  have fr111 : Same c p s m111 := Same.advance h.frame c.base 110 .x11 (c.frame+64)
  have fr112 : Same c p s m112 := Same.advance fr111 c.base 111 .x12 (c.frame+80)
  have mem : view p m112 = (view p t) := by
    simp only [m112,m111,m110,kept_view,store_view e]
  have saved : Slots c s (view p m112) := by
    simp only [mem]
    exact h.saved
  refine ⟨m112,(r110 (r111 (.done _))),⟨⟨l112.stable,fr112,saved⟩,l112.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m112,m111,m110,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]

theorem answer (e : Boundary c p s)
    (h : At c p s t (c.base+452))
    (val110 : (view p t).read64 (c.frame+80) = word (alternate c.a.q)) :
    ∃ u, Segment c.base c.caller t (answerEvents c) u ∧ At c p s u (c.base+456) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x13 = some (word (alternate c.a.q)) := by
  let m113 := t
  have l113 : Live c p s m113 113 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p113_2 : m113.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok113 : c.access (c.frame+80) 8 := ⟨rfl,(.inl ⟨80,by decide,by decide,by decide,rfl⟩)⟩
  have value113 : loadWord p m113 (c.frame+80) = word (alternate c.a.q) := by
    rw [readView]
    simp only [m113,kept_view,store_view e]
    exact val110
  let m114 := advanceRegister c.base 113 m113 .x13 (word (alternate c.a.q))
  obtain ⟨h113,l114⟩ := l113.load (j:=114) (ptr:=c.frame) (a:=c.frame+80) (word:=word (alternate c.a.q)) e
    (.Regidx 2) (.Regidx 13) 80 .x13 id rfl ok113 (e.readAligned _ _ ok113) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p113_2)) value113 put13 rfl (by decide) rfl
  have r113 : Recorded c (event c.base 113 (some (c.frame+80,8))) m113 m114 := by
    apply h113.recorded
    change event c.base 113 ((m113.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p113_2]; rfl
  have fr114 : Same c p s m114 := Same.advance h.frame c.base 113 .x13 (word (alternate c.a.q))
  have mem : view p m114 = (view p t) := by
    simp only [m114,m113,kept_view,store_view e]
  have saved : Slots c s (view p m114) := by
    simp only [mem]
    exact h.saved
  refine ⟨m114,(r113 (.done _)),⟨⟨l114.stable,fr114,saved⟩,l114.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.ConnTeardown.RISCV64
