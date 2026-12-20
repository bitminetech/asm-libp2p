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

theorem getSize (e : Boundary c p s)
    (h : At c p s t (c.base+296))
    (val70 : (view p t).read64 (c.frame+128) = x) :
    ∃ u, Segment c.base c.caller t (getSizeEvents c) u ∧ At c p s u (c.base+300) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = some (x) := by
  let m74 := t
  have l74 : Live c p s m74 74 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p74_2 : m74.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok74 : c.access (c.frame+128) 8 := ⟨rfl,(.inl ⟨128,by decide,by decide,by decide,rfl⟩)⟩
  have value74 : loadWord p m74 (c.frame+128) = x := by
    rw [readView]
    simp only [m74,kept_view,store_view e]
    exact val70
  let m75 := advanceRegister c.base 74 m74 .x16 (x)
  obtain ⟨h74,l75⟩ := l74.load (j:=75) (ptr:=c.frame) (a:=c.frame+128) (word:=x) e
    (.Regidx 2) (.Regidx 16) 128 .x16 id rfl ok74 (e.readAligned _ _ ok74) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p74_2)) value74 put16 rfl (by decide) rfl
  have r74 : Recorded c (event c.base 74 (some (c.frame+128,8))) m74 m75 := by
    apply h74.recorded
    change event c.base 74 ((m74.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p74_2]; rfl
  have fr75 : Same c p s m75 := Same.advance h.frame c.base 74 .x16 (x)
  have mem : view p m75 = (view p t) := by
    simp only [m75,m74,kept_view,store_view e]
  have saved : Slots c s (view p m75) := by
    simp only [mem]
    exact h.saved
  refine ⟨m75,(r74 (.done _)),⟨⟨l75.stable,fr75,saved⟩,l75.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m75,m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem startTopic (e : Boundary c p s)
    (h : At c p s t (c.base+312))
    (in6 : t.regs.get? .x16 = some (x))
    (val74 : (view p t).read64 (c.frame+120) = y) :
    ∃ u, Segment c.base c.caller t (startTopicEvents c) u ∧ At c p s u (c.base+332) ∧
      (view p u) = ((view p t).write64 (c.frame+192) (x)) ∧
      u.regs.get? .x14 = some ((c.a.state + y)) ∧
      u.regs.get? .x15 = some (c.frame+208) ∧
      u.regs.get? .x16 = some (x) := by
  let m78 := t
  have l78 : Live c p s m78 78 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p78_2 : m78.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ok78 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value78 : loadWord p m78 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m78,kept_view,store_view e]
    exact h.saved.state
  let m79 := advanceRegister c.base 78 m78 .x14 (c.a.state)
  obtain ⟨h78,l79⟩ := l78.load (j:=79) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 14) 16 .x14 id rfl ok78 (e.readAligned _ _ ok78) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p78_2)) value78 put14 rfl (by decide) rfl
  have r78 : Recorded c (event c.base 78 (some (c.frame+16,8))) m78 m79 := by
    apply h78.recorded
    change event c.base 78 ((m78.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p78_2]; rfl
  have p79_2 : m79.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ok79 : c.access (c.frame+120) 8 := ⟨rfl,(.inl ⟨120,by decide,by decide,by decide,rfl⟩)⟩
  have value79 : loadWord p m79 (c.frame+120) = y := by
    rw [readView]
    simp only [m79,m78,kept_view,store_view e]
    exact val74
  let m80 := advanceRegister c.base 79 m79 .x15 (y)
  obtain ⟨h79,l80⟩ := l79.load (j:=80) (ptr:=c.frame) (a:=c.frame+120) (word:=y) e
    (.Regidx 2) (.Regidx 15) 120 .x15 id rfl ok79 (e.readAligned _ _ ok79) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p79_2)) value79 put15 rfl (by decide) rfl
  have r79 : Recorded c (event c.base 79 (some (c.frame+120,8))) m79 m80 := by
    apply h79.recorded
    change event c.base 79 ((m79.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p79_2]; rfl
  have p80_14 : m80.regs.get? .x14 = some (c.a.state) := by
    simp (disch := decide) only [m80,m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have p80_15 : m80.regs.get? .x15 = some (y) := by
    simp (disch := decide) only [m80,m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ex80 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 80 m80) _ (.Regidx 14) (.Regidx 15) (.Regidx 14) .ADD (c.a.state) (y)
    (reg14 _ _ ((prepare_read (by decide)).trans p80_14)) (reg15 _ _ ((prepare_read (by decide)).trans p80_15)) (put14 _ _)
  let m81 := advanceRegister c.base 80 m80 .x14 ((c.a.state + y))
  obtain ⟨h80,l81⟩ := l80.writeReg (j:=81) e .x14 ((c.a.state + y)) rfl (by decide) rfl ex80
  have r80 : Recorded c (event c.base 80) m80 m81 := h80.recorded rfl
  have p81_2 : m81.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m81,m80,m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ex81 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 81 m81) _ (.Regidx 2) (.Regidx 15) .ADDI (c.frame) 208
    (read_x2 _ _ ((prepare_read (by decide)).trans p81_2)) (put15 _ _)
  let m82 := advanceRegister c.base 81 m81 .x15 (c.frame+208)
  obtain ⟨h81,l82⟩ := l81.writeReg (j:=82) e .x15 (c.frame+208) rfl (by decide) rfl ex81
  have r81 : Recorded c (event c.base 81) m81 m82 := h81.recorded rfl
  have p82_2 : m82.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m82,m81,m80,m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have p82_16 : m82.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m82,m81,m80,m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]
  have ok82 : c.writable (c.frame+192) := (.inl ⟨192,by decide,by decide,by decide,rfl⟩)
  let m83 := storeAdvanced p c.base 82 m82 (c.frame+192) (x)
  obtain ⟨h82,l83⟩ := l82.store (j:=83) (ptr:=c.frame) (a:=c.frame+192) (word:=x) e
    (.Regidx 16) (.Regidx 2) 192 rfl ok82 (e.writeAligned _ ok82) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p82_2)) (reg16 _ _ ((prepare_read (by decide)).trans p82_16)) rfl
  have r82 : Recorded c (event c.base 82 (some (c.frame+192,8))) m82 m83 := by
    apply h82.recorded
    change event c.base 82 ((m82.regs.get? .x2).map fun a => (a+192#64,8)) = _
    rw [p82_2]; rfl
  have fr79 : Same c p s m79 := Same.advance h.frame c.base 78 .x14 (c.a.state)
  have fr80 : Same c p s m80 := Same.advance fr79 c.base 79 .x15 (y)
  have fr81 : Same c p s m81 := Same.advance fr80 c.base 80 .x14 ((c.a.state + y))
  have fr82 : Same c p s m82 := Same.advance fr81 c.base 81 .x15 (c.frame+208)
  have fr83 : Same c p s m83 := store_frame e fr82 ok82
  have mem : view p m83 = ((view p t).write64 (c.frame+192) (x)) := by
    simp only [m83,m82,m81,m80,m79,m78,kept_view,store_view e]
  have saved : Slots c s (view p m83) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 192 (by decide) (by decide) (by decide) (x))
  refine ⟨m83,(r78 (r79 (r80 (r81 (r82 (.done _)))))),⟨⟨l83.stable,fr83,saved⟩,l83.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m83,m82,m81,m80,m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in6]


theorem hashArgs (e : Boundary c p s)
    (h : At c p s t (c.base+356)) :
    ∃ u, Segment c.base c.caller t (hashArgsEvents c) u ∧ At c p s u (c.base+368) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.frame+208) ∧
      u.regs.get? .x11 = some (c.frame+192) ∧
      u.regs.get? .x12 = some (c.frame+200) := by
  let m89 := t
  have l89 : Live c p s m89 89 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p89_2 : m89.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex89 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 89 m89) _ (.Regidx 2) (.Regidx 10) .ADDI (c.frame) 208
    (read_x2 _ _ ((prepare_read (by decide)).trans p89_2)) (put10 _ _)
  let m90 := advanceRegister c.base 89 m89 .x10 (c.frame+208)
  obtain ⟨h89,l90⟩ := l89.writeReg (j:=90) e .x10 (c.frame+208) rfl (by decide) rfl ex89
  have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
  have p90_2 : m90.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex90 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 90 m90) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 192
    (read_x2 _ _ ((prepare_read (by decide)).trans p90_2)) (put11 _ _)
  let m91 := advanceRegister c.base 90 m90 .x11 (c.frame+192)
  obtain ⟨h90,l91⟩ := l90.writeReg (j:=91) e .x11 (c.frame+192) rfl (by decide) rfl ex90
  have r90 : Recorded c (event c.base 90) m90 m91 := h90.recorded rfl
  have p91_2 : m91.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex91 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 91 m91) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 200
    (read_x2 _ _ ((prepare_read (by decide)).trans p91_2)) (put12 _ _)
  let m92 := advanceRegister c.base 91 m91 .x12 (c.frame+200)
  obtain ⟨h91,l92⟩ := l91.writeReg (j:=92) e .x12 (c.frame+200) rfl (by decide) rfl ex91
  have r91 : Recorded c (event c.base 91) m91 m92 := h91.recorded rfl
  have fr90 : Same c p s m90 := Same.advance h.frame c.base 89 .x10 (c.frame+208)
  have fr91 : Same c p s m91 := Same.advance fr90 c.base 90 .x11 (c.frame+192)
  have fr92 : Same c p s m92 := Same.advance fr91 c.base 91 .x12 (c.frame+200)
  have mem : view p m92 = (view p t) := by
    simp only [m92,m91,m90,m89,kept_view,store_view e]
  have saved : Slots c s (view p m92) := by
    simp only [mem]
    exact h.saved
  refine ⟨m92,(r89 (r90 (r91 (.done _)))),⟨⟨l92.stable,fr92,saved⟩,l92.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem findArgs (e : Boundary c p s)
    (h : At c p s t (c.base+372)) :
    ∃ u, Segment c.base c.caller t (findArgsEvents c) u ∧ At c p s u (c.base+384) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+192) ∧
      u.regs.get? .x12 = some (c.frame+464) := by
  let m93 := t
  have l93 : Live c p s m93 93 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p93_2 : m93.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m93,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok93 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value93 : loadWord p m93 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m93,kept_view,store_view e]
    exact h.saved.state
  let m94 := advanceRegister c.base 93 m93 .x10 (c.a.state)
  obtain ⟨h93,l94⟩ := l93.load (j:=94) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok93 (e.readAligned _ _ ok93) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p93_2)) value93 put10 rfl (by decide) rfl
  have r93 : Recorded c (event c.base 93 (some (c.frame+16,8))) m93 m94 := by
    apply h93.recorded
    change event c.base 93 ((m93.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p93_2]; rfl
  have p94_2 : m94.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m94,m93,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex94 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 94 m94) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 192
    (read_x2 _ _ ((prepare_read (by decide)).trans p94_2)) (put11 _ _)
  let m95 := advanceRegister c.base 94 m94 .x11 (c.frame+192)
  obtain ⟨h94,l95⟩ := l94.writeReg (j:=95) e .x11 (c.frame+192) rfl (by decide) rfl ex94
  have r94 : Recorded c (event c.base 94) m94 m95 := h94.recorded rfl
  have p95_2 : m95.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m95,m94,m93,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex95 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 95 m95) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 464
    (read_x2 _ _ ((prepare_read (by decide)).trans p95_2)) (put12 _ _)
  let m96 := advanceRegister c.base 95 m95 .x12 (c.frame+464)
  obtain ⟨h95,l96⟩ := l95.writeReg (j:=96) e .x12 (c.frame+464) rfl (by decide) rfl ex95
  have r95 : Recorded c (event c.base 95) m95 m96 := h95.recorded rfl
  have fr94 : Same c p s m94 := Same.advance h.frame c.base 93 .x10 (c.a.state)
  have fr95 : Same c p s m95 := Same.advance fr94 c.base 94 .x11 (c.frame+192)
  have fr96 : Same c p s m96 := Same.advance fr95 c.base 95 .x12 (c.frame+464)
  have mem : view p m96 = (view p t) := by
    simp only [m96,m95,m94,m93,kept_view,store_view e]
  have saved : Slots c s (view p m96) := by
    simp only [mem]
    exact h.saved
  refine ⟨m96,(r93 (r94 (r95 (.done _)))),⟨⟨l96.stable,fr96,saved⟩,l96.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m96,m95,m94,m93,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem getIndex (e : Boundary c p s)
    (h : At c p s t (c.base+388))
    (val93 : (view p t).read64 (c.frame+464) = x) :
    ∃ u, Segment c.base c.caller t (getIndexEvents c) u ∧ At c p s u (c.base+392) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) := by
  let m97 := t
  have l97 : Live c p s m97 97 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p97_2 : m97.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok97 : c.access (c.frame+464) 8 := ⟨rfl,(.inl ⟨464,by decide,by decide,by decide,rfl⟩)⟩
  have value97 : loadWord p m97 (c.frame+464) = x := by
    rw [readView]
    simp only [m97,kept_view,store_view e]
    exact val93
  let m98 := advanceRegister c.base 97 m97 .x14 (x)
  obtain ⟨h97,l98⟩ := l97.load (j:=98) (ptr:=c.frame) (a:=c.frame+464) (word:=x) e
    (.Regidx 2) (.Regidx 14) 464 .x14 id rfl ok97 (e.readAligned _ _ ok97) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p97_2)) value97 put14 rfl (by decide) rfl
  have r97 : Recorded c (event c.base 97 (some (c.frame+464,8))) m97 m98 := by
    apply h97.recorded
    change event c.base 97 ((m97.regs.get? .x2).map fun a => (a+464#64,8)) = _
    rw [p97_2]; rfl
  have fr98 : Same c p s m98 := Same.advance h.frame c.base 97 .x14 (x)
  have mem : view p m98 = (view p t) := by
    simp only [m98,m97,kept_view,store_view e]
  have saved : Slots c s (view p m98) := by
    simp only [mem]
    exact h.saved
  refine ⟨m98,(r97 (.done _)),⟨⟨l98.stable,fr98,saved⟩,l98.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m98,m97,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcMsg.RISCV64
