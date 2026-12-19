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
theorem peerOffsetOf (e : Boundary c p s) {r : StreamKill.Request}
    (h : At c p s t (c.base+296))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in6 : t.regs.get? .x16 = some (r.free.peer))
    (val72 : (view p t).read64 (c.a.state+1328) = word c.a.q.peers) :
    ∃ u, Segment c.base c.caller t (peerOffsetOfEvents c) u ∧ At c p s u (c.base+312) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x16 = some (((r.free.peer * (184#64)) + word c.a.q.peers)) := by
  let m74 := t
  have l74 : Live c p s m74 74 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex74 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 74 m74) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 184
    rfl (put17 _ _)
  let m75 := advanceRegister c.base 74 m74 .x17 ((184#64))
  obtain ⟨h74,l75⟩ := l74.writeReg (j:=75) e .x17 ((184#64)) rfl (by decide) rfl ex74
  have r74 : Recorded c (event c.base 74) m74 m75 := h74.recorded rfl
  have p75_16 : m75.regs.get? .x16 = some (r.free.peer) := by
    simp (disch := decide) only [m75,m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p75_17 : m75.regs.get? .x17 = some ((184#64)) := by
    simp (disch := decide) only [m75,m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ex75 := ShellSize.RISCV64.execute_multiply (prepared c.base 75 m75) (.Regidx 16) (.Regidx 17) (.Regidx 16) _ _ _
    (reg16 _ _ ((prepare_read (by decide)).trans p75_16)) (reg17 _ _ ((prepare_read (by decide)).trans p75_17)) (put16 _ _)
  let m76 := advanceRegister c.base 75 m75 .x16 ((r.free.peer * (184#64)))
  obtain ⟨h75,l76⟩ := l75.writeReg (j:=76) e .x16 ((r.free.peer * (184#64))) rfl (by decide) rfl ex75
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  have p76_10 : m76.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m76,m75,m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok76 : c.access (c.a.state+1328) 8 := ⟨rfl,(.inr (.config 1328 (by decide) (by decide)))⟩
  have value76 : loadWord p m76 (c.a.state+1328) = word c.a.q.peers := by
    rw [readView]
    simp only [m76,m75,m74,kept_view,store_view e]
    exact val72
  let m77 := advanceRegister c.base 76 m76 .x17 (word c.a.q.peers)
  obtain ⟨h76,l77⟩ := l76.load (j:=77) (ptr:=c.a.state) (a:=c.a.state+1328) (word:=word c.a.q.peers) e
    (.Regidx 10) (.Regidx 17) 1328 .x17 id rfl ok76 (e.readAligned _ _ ok76) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p76_10)) value76 put17 rfl (by decide) rfl
  have r76 : Recorded c (event c.base 76 (some (c.a.state+1328,8))) m76 m77 := by
    apply h76.recorded
    change event c.base 76 ((m76.regs.get? .x10).map fun a => (a+1328#64,8)) = _
    rw [p76_10]; rfl
  have p77_16 : m77.regs.get? .x16 = some ((r.free.peer * (184#64))) := by
    simp (disch := decide) only [m77,m76,m75,m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p77_17 : m77.regs.get? .x17 = some (word c.a.q.peers) := by
    simp (disch := decide) only [m77,m76,m75,m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ex77 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 77 m77) _ (.Regidx 16) (.Regidx 17) (.Regidx 16) .ADD ((r.free.peer * (184#64))) (word c.a.q.peers)
    (reg16 _ _ ((prepare_read (by decide)).trans p77_16)) (reg17 _ _ ((prepare_read (by decide)).trans p77_17)) (put16 _ _)
  let m78 := advanceRegister c.base 77 m77 .x16 (((r.free.peer * (184#64)) + word c.a.q.peers))
  obtain ⟨h77,l78⟩ := l77.writeReg (j:=78) e .x16 (((r.free.peer * (184#64)) + word c.a.q.peers)) rfl (by decide) rfl ex77
  have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
  have fr75 : Same c p s m75 := Same.advance h.frame c.base 74 .x17 ((184#64))
  have fr76 : Same c p s m76 := Same.advance fr75 c.base 75 .x16 ((r.free.peer * (184#64)))
  have fr77 : Same c p s m77 := Same.advance fr76 c.base 76 .x17 (word c.a.q.peers)
  have fr78 : Same c p s m78 := Same.advance fr77 c.base 77 .x16 (((r.free.peer * (184#64)) + word c.a.q.peers))
  have mem : view p m78 = (view p t) := by
    simp only [m78,m77,m76,m75,m74,kept_view,store_view e]
  have saved : Slots c s (view p m78) := by
    simp only [mem]
    exact h.saved
  refine ⟨m78,(r74 (r75 (r76 (r77 (.done _))))),⟨⟨l78.stable,fr78,saved⟩,l78.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m78,m77,m76,m75,m74,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]

theorem rowPointer (e : Boundary c p s) {r : StreamKill.Request}
    (h : At c p s t (c.base+312))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in6 : t.regs.get? .x16 = some (word (StreamFree.gossip r.free))) :
    ∃ u, Segment c.base c.caller t (rowPointerEvents c) u ∧ At c p s u (c.base+320) ∧
      (view p u) = ((view p t).write64 (c.frame+120) (word (StreamFree.gossip r.free))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x16 = some ((word (StreamFree.gossip r.free) + c.a.state)) := by
  let m78 := t
  have l78 : Live c p s m78 78 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p78_2 : m78.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p78_16 : m78.regs.get? .x16 = some (word (StreamFree.gossip r.free)) := by
    simp (disch := decide) only [m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ok78 : c.writable (c.frame+120) := (.inl ⟨120,by decide,by decide,by decide,rfl⟩)
  let m79 := storeAdvanced p c.base 78 m78 (c.frame+120) (word (StreamFree.gossip r.free))
  obtain ⟨h78,l79⟩ := l78.store (j:=79) (ptr:=c.frame) (a:=c.frame+120) (word:=word (StreamFree.gossip r.free)) e
    (.Regidx 16) (.Regidx 2) 120 rfl ok78 (e.writeAligned _ ok78) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p78_2)) (reg16 _ _ ((prepare_read (by decide)).trans p78_16)) rfl
  have r78 : Recorded c (event c.base 78 (some (c.frame+120,8))) m78 m79 := by
    apply h78.recorded
    change event c.base 78 ((m78.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p78_2]; rfl
  have p79_16 : m79.regs.get? .x16 = some (word (StreamFree.gossip r.free)) := by
    simp (disch := decide) only [m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have p79_10 : m79.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]
  have ex79 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 79 m79) _ (.Regidx 16) (.Regidx 10) (.Regidx 16) .ADD (word (StreamFree.gossip r.free)) (c.a.state)
    (reg16 _ _ ((prepare_read (by decide)).trans p79_16)) (reg10 _ _ ((prepare_read (by decide)).trans p79_10)) (put16 _ _)
  let m80 := advanceRegister c.base 79 m79 .x16 ((word (StreamFree.gossip r.free) + c.a.state))
  obtain ⟨h79,l80⟩ := l79.writeReg (j:=80) e .x16 ((word (StreamFree.gossip r.free) + c.a.state)) rfl (by decide) rfl ex79
  have r79 : Recorded c (event c.base 79) m79 m80 := h79.recorded rfl
  have fr79 : Same c p s m79 := store_frame e h.frame ok78
  have fr80 : Same c p s m80 := Same.advance fr79 c.base 79 .x16 ((word (StreamFree.gossip r.free) + c.a.state))
  have mem : view p m80 = ((view p t).write64 (c.frame+120) (word (StreamFree.gossip r.free))) := by
    simp only [m80,m79,m78,kept_view,store_view e]
  have saved : Slots c s (view p m80) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) (word (StreamFree.gossip r.free)))
  refine ⟨m80,(r78 (r79 (.done _))),⟨⟨l80.stable,fr80,saved⟩,l80.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m80,m79,m78,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in6]

theorem recordOffset (e : Boundary c p s)
    (h : At c p s t (c.base+392))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.q.peer))
    (in6 : t.regs.get? .x16 = some (word (conn c.a.q)))
    (val97 : (view p t).read64 (c.a.state+1328) = word c.a.q.peers) :
    ∃ u, Segment c.base c.caller t (recordOffsetEvents c) u ∧ At c p s u (c.base+408) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (((c.a.q.peer * (184#64)) + word c.a.q.peers)) ∧
      u.regs.get? .x16 = some (word (conn c.a.q)) := by
  let m98 := t
  have l98 : Live c p s m98 98 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex98 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 98 m98) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 184
    rfl (put15 _ _)
  let m99 := advanceRegister c.base 98 m98 .x15 ((184#64))
  obtain ⟨h98,l99⟩ := l98.writeReg (j:=99) e .x15 ((184#64)) rfl (by decide) rfl ex98
  have r98 : Recorded c (event c.base 98) m98 m99 := h98.recorded rfl
  have p99_13 : m99.regs.get? .x13 = some (c.a.q.peer) := by
    simp (disch := decide) only [m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]
  have p99_15 : m99.regs.get? .x15 = some ((184#64)) := by
    simp (disch := decide) only [m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]
  have ex99 := ShellSize.RISCV64.execute_multiply (prepared c.base 99 m99) (.Regidx 13) (.Regidx 15) (.Regidx 13) _ _ _
    (reg13 _ _ ((prepare_read (by decide)).trans p99_13)) (reg15 _ _ ((prepare_read (by decide)).trans p99_15)) (put13 _ _)
  let m100 := advanceRegister c.base 99 m99 .x13 ((c.a.q.peer * (184#64)))
  obtain ⟨h99,l100⟩ := l99.writeReg (j:=100) e .x13 ((c.a.q.peer * (184#64))) rfl (by decide) rfl ex99
  have r99 : Recorded c (event c.base 99) m99 m100 := h99.recorded rfl
  have p100_10 : m100.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]
  have ok100 : c.access (c.a.state+1328) 8 := ⟨rfl,(.inr (.config 1328 (by decide) (by decide)))⟩
  have value100 : loadWord p m100 (c.a.state+1328) = word c.a.q.peers := by
    rw [readView]
    simp only [m100,m99,m98,kept_view,store_view e]
    exact val97
  let m101 := advanceRegister c.base 100 m100 .x15 (word c.a.q.peers)
  obtain ⟨h100,l101⟩ := l100.load (j:=101) (ptr:=c.a.state) (a:=c.a.state+1328) (word:=word c.a.q.peers) e
    (.Regidx 10) (.Regidx 15) 1328 .x15 id rfl ok100 (e.readAligned _ _ ok100) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p100_10)) value100 put15 rfl (by decide) rfl
  have r100 : Recorded c (event c.base 100 (some (c.a.state+1328,8))) m100 m101 := by
    apply h100.recorded
    change event c.base 100 ((m100.regs.get? .x10).map fun a => (a+1328#64,8)) = _
    rw [p100_10]; rfl
  have p101_13 : m101.regs.get? .x13 = some ((c.a.q.peer * (184#64))) := by
    simp (disch := decide) only [m101,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]
  have p101_15 : m101.regs.get? .x15 = some (word c.a.q.peers) := by
    simp (disch := decide) only [m101,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]
  have ex101 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 101 m101) _ (.Regidx 13) (.Regidx 15) (.Regidx 13) .ADD ((c.a.q.peer * (184#64))) (word c.a.q.peers)
    (reg13 _ _ ((prepare_read (by decide)).trans p101_13)) (reg15 _ _ ((prepare_read (by decide)).trans p101_15)) (put13 _ _)
  let m102 := advanceRegister c.base 101 m101 .x13 (((c.a.q.peer * (184#64)) + word c.a.q.peers))
  obtain ⟨h101,l102⟩ := l101.writeReg (j:=102) e .x13 (((c.a.q.peer * (184#64)) + word c.a.q.peers)) rfl (by decide) rfl ex101
  have r101 : Recorded c (event c.base 101) m101 m102 := h101.recorded rfl
  have fr99 : Same c p s m99 := Same.advance h.frame c.base 98 .x15 ((184#64))
  have fr100 : Same c p s m100 := Same.advance fr99 c.base 99 .x13 ((c.a.q.peer * (184#64)))
  have fr101 : Same c p s m101 := Same.advance fr100 c.base 100 .x15 (word c.a.q.peers)
  have fr102 : Same c p s m102 := Same.advance fr101 c.base 101 .x13 (((c.a.q.peer * (184#64)) + word c.a.q.peers))
  have mem : view p m102 = (view p t) := by
    simp only [m102,m101,m100,m99,m98,kept_view,store_view e]
  have saved : Slots c s (view p m102) := by
    simp only [mem]
    exact h.saved
  refine ⟨m102,(r98 (r99 (r100 (r101 (.done _))))),⟨⟨l102.stable,fr102,saved⟩,l102.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m102,m101,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]

theorem peerPointer (e : Boundary c p s)
    (h : At c p s t (c.base+408))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (word (peerOffset c.a.q)))
    (in6 : t.regs.get? .x16 = some (word (conn c.a.q))) :
    ∃ u, Segment c.base c.caller t (peerPointerEvents c) u ∧ At c p s u (c.base+412) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some ((word (peerOffset c.a.q) + c.a.state)) ∧
      u.regs.get? .x16 = some (word (conn c.a.q)) := by
  let m102 := t
  have l102 : Live c p s m102 102 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p102_13 : m102.regs.get? .x13 = some (word (peerOffset c.a.q)) := by
    simp (disch := decide) only [m102,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]
  have p102_10 : m102.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m102,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]
  have ex102 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 102 m102) _ (.Regidx 13) (.Regidx 10) (.Regidx 13) .ADD (word (peerOffset c.a.q)) (c.a.state)
    (reg13 _ _ ((prepare_read (by decide)).trans p102_13)) (reg10 _ _ ((prepare_read (by decide)).trans p102_10)) (put13 _ _)
  let m103 := advanceRegister c.base 102 m102 .x13 ((word (peerOffset c.a.q) + c.a.state))
  obtain ⟨h102,l103⟩ := l102.writeReg (j:=103) e .x13 ((word (peerOffset c.a.q) + c.a.state)) rfl (by decide) rfl ex102
  have r102 : Recorded c (event c.base 102) m102 m103 := h102.recorded rfl
  have fr103 : Same c p s m103 := Same.advance h.frame c.base 102 .x13 ((word (peerOffset c.a.q) + c.a.state))
  have mem : view p m103 = (view p t) := by
    simp only [m103,m102,kept_view,store_view e]
  have saved : Slots c s (view p m103) := by
    simp only [mem]
    exact h.saved
  refine ⟨m103,(r102 (.done _)),⟨⟨l103.stable,fr103,saved⟩,l103.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m103,m102,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]


end Libp2p.ConnTeardown.RISCV64
