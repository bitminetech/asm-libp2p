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
theorem rememberPeer (e : Boundary c p s) (bound : c.a.q.peer ≠ -1)
    (h : At c p s t (c.base+412))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.peer))
    (in6 : t.regs.get? .x16 = some (word (conn c.a.q)))
    (val101 : (view p t).read64 (c.a.peer+8) = c.a.q.primary) :
    ∃ u, Segment c.base c.caller t (rememberPeerEvents c) u ∧ At c p s u (c.base+420) ∧
      (view p u) = ((view p t).write64 (c.frame+56) (c.a.peer)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x15 = some (c.a.q.primary) ∧
      u.regs.get? .x16 = some (word (conn c.a.q)) := by
  let m103 := t
  have l103 : Live c p s m103 103 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p103_2 : m103.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m103,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]
  have p103_13 : m103.regs.get? .x13 = some (c.a.peer) := by
    simp (disch := decide) only [m103,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]
  have ok103 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,by decide,rfl⟩)
  let m104 := storeAdvanced p c.base 103 m103 (c.frame+56) (c.a.peer)
  obtain ⟨h103,l104⟩ := l103.store (j:=104) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.peer) e
    (.Regidx 13) (.Regidx 2) 56 rfl ok103 (e.writeAligned _ ok103) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p103_2)) (reg13 _ _ ((prepare_read (by decide)).trans p103_13)) rfl
  have r103 : Recorded c (event c.base 103 (some (c.frame+56,8))) m103 m104 := by
    apply h103.recorded
    change event c.base 103 ((m103.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p103_2]; rfl
  have p104_13 : m104.regs.get? .x13 = some (c.a.peer) := by
    simp (disch := decide) only [m104,m103,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]
  have ok104 : c.access (c.a.peer+8) 8 := ⟨rfl,(.inr (.peerField bound 8 (by decide) (by decide)))⟩
  have value104 : loadWord p m104 (c.a.peer+8) = c.a.q.primary := by
    rw [readView]
    simp only [m104,m103,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.peer+8) (keepStore _ _ (p:=c.frame+56) (fun y hx hy => e.stackApart y (e.slot _ ⟨56,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.peerField bound 8 (by decide) (by decide)) hy)))]
    exact val101
  let m105 := advanceRegister c.base 104 m104 .x15 (c.a.q.primary)
  obtain ⟨h104,l105⟩ := l104.load (j:=105) (ptr:=c.a.peer) (a:=c.a.peer+8) (word:=c.a.q.primary) e
    (.Regidx 13) (.Regidx 15) 8 .x15 id rfl ok104 (e.readAligned _ _ ok104) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p104_13)) value104 put15 rfl (by decide) rfl
  have r104 : Recorded c (event c.base 104 (some (c.a.peer+8,8))) m104 m105 := by
    apply h104.recorded
    change event c.base 104 ((m104.regs.get? .x13).map fun a => (a+8#64,8)) = _
    rw [p104_13]; rfl
  have fr104 : Same c p s m104 := store_frame e h.frame ok103
  have fr105 : Same c p s m105 := Same.advance fr104 c.base 104 .x15 (c.a.q.primary)
  have mem : view p m105 = ((view p t).write64 (c.frame+56) (c.a.peer)) := by
    simp only [m105,m104,m103,kept_view,store_view e]
  have saved : Slots c s (view p m105) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 56 (by decide) (by decide) (by decide) (c.a.peer))
  refine ⟨m105,(r103 (r104 (.done _))),⟨⟨l105.stable,fr105,saved⟩,l105.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m105,m104,m103,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in6]

theorem primaryOffset (e : Boundary c p s)
    (h : At c p s t (c.base+420))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in5 : t.regs.get? .x15 = some (c.a.q.primary))
    (in6 : t.regs.get? .x16 = some (word (conn c.a.q)))
    (val104 : (view p t).read64 (c.a.state+1296) = word c.a.q.connections) :
    ∃ u, Segment c.base c.caller t (primaryOffsetEvents c) u ∧ At c p s u (c.base+436) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x15 = some (((c.a.q.primary * (1680#64)) + word c.a.q.connections)) ∧
      u.regs.get? .x16 = some (word (conn c.a.q)) := by
  let m105 := t
  have l105 : Live c p s m105 105 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex105 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 105 m105) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 1680
    rfl (put17 _ _)
  let m106 := advanceRegister c.base 105 m105 .x17 ((1680#64))
  obtain ⟨h105,l106⟩ := l105.writeReg (j:=106) e .x17 ((1680#64)) rfl (by decide) rfl ex105
  have r105 : Recorded c (event c.base 105) m105 m106 := h105.recorded rfl
  have p106_15 : m106.regs.get? .x15 = some (c.a.q.primary) := by
    simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in5,in6]
  have p106_17 : m106.regs.get? .x17 = some ((1680#64)) := by
    simp (disch := decide) only [m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in5,in6]
  have ex106 := ShellSize.RISCV64.execute_multiply (prepared c.base 106 m106) (.Regidx 15) (.Regidx 17) (.Regidx 15) _ _ _
    (reg15 _ _ ((prepare_read (by decide)).trans p106_15)) (reg17 _ _ ((prepare_read (by decide)).trans p106_17)) (put15 _ _)
  let m107 := advanceRegister c.base 106 m106 .x15 ((c.a.q.primary * (1680#64)))
  obtain ⟨h106,l107⟩ := l106.writeReg (j:=107) e .x15 ((c.a.q.primary * (1680#64))) rfl (by decide) rfl ex106
  have r106 : Recorded c (event c.base 106) m106 m107 := h106.recorded rfl
  have p107_10 : m107.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m107,m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in5,in6]
  have ok107 : c.access (c.a.state+1296) 8 := ⟨rfl,(.inr (.config 1296 (by decide) (by decide)))⟩
  have value107 : loadWord p m107 (c.a.state+1296) = word c.a.q.connections := by
    rw [readView]
    simp only [m107,m106,m105,kept_view,store_view e]
    exact val104
  let m108 := advanceRegister c.base 107 m107 .x17 (word c.a.q.connections)
  obtain ⟨h107,l108⟩ := l107.load (j:=108) (ptr:=c.a.state) (a:=c.a.state+1296) (word:=word c.a.q.connections) e
    (.Regidx 10) (.Regidx 17) 1296 .x17 id rfl ok107 (e.readAligned _ _ ok107) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p107_10)) value107 put17 rfl (by decide) rfl
  have r107 : Recorded c (event c.base 107 (some (c.a.state+1296,8))) m107 m108 := by
    apply h107.recorded
    change event c.base 107 ((m107.regs.get? .x10).map fun a => (a+1296#64,8)) = _
    rw [p107_10]; rfl
  have p108_15 : m108.regs.get? .x15 = some ((c.a.q.primary * (1680#64))) := by
    simp (disch := decide) only [m108,m107,m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in5,in6]
  have p108_17 : m108.regs.get? .x17 = some (word c.a.q.connections) := by
    simp (disch := decide) only [m108,m107,m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in5,in6]
  have ex108 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 108 m108) _ (.Regidx 15) (.Regidx 17) (.Regidx 15) .ADD ((c.a.q.primary * (1680#64))) (word c.a.q.connections)
    (reg15 _ _ ((prepare_read (by decide)).trans p108_15)) (reg17 _ _ ((prepare_read (by decide)).trans p108_17)) (put15 _ _)
  let m109 := advanceRegister c.base 108 m108 .x15 (((c.a.q.primary * (1680#64)) + word c.a.q.connections))
  obtain ⟨h108,l109⟩ := l108.writeReg (j:=109) e .x15 (((c.a.q.primary * (1680#64)) + word c.a.q.connections)) rfl (by decide) rfl ex108
  have r108 : Recorded c (event c.base 108) m108 m109 := h108.recorded rfl
  have fr106 : Same c p s m106 := Same.advance h.frame c.base 105 .x17 ((1680#64))
  have fr107 : Same c p s m107 := Same.advance fr106 c.base 106 .x15 ((c.a.q.primary * (1680#64)))
  have fr108 : Same c p s m108 := Same.advance fr107 c.base 107 .x17 (word c.a.q.connections)
  have fr109 : Same c p s m109 := Same.advance fr108 c.base 108 .x15 (((c.a.q.primary * (1680#64)) + word c.a.q.connections))
  have mem : view p m109 = (view p t) := by
    simp only [m109,m108,m107,m106,m105,kept_view,store_view e]
  have saved : Slots c s (view p m109) := by
    simp only [mem]
    exact h.saved
  refine ⟨m109,(r105 (r106 (r107 (r108 (.done _))))),⟨⟨l109.stable,fr109,saved⟩,l109.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m109,m108,m107,m106,m105,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in5,in6]

theorem replacement (e : Boundary c p s)
    (h : At c p s t (c.base+460))
    (in3 : t.regs.get? .x13 = some (word (alternate c.a.q)))
    (val114 : (view p t).read64 (c.frame+56) = c.a.peer)
    (val115 : (view p t).read64 (c.a.state+1296) = word c.a.q.connections) :
    ∃ u, Segment c.base c.caller t (replacementEvents c) u ∧ At c p s u (c.base+480) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (word (alternate c.a.q)) ∧
      u.regs.get? .x14 = some (c.a.peer) ∧
      u.regs.get? .x16 = some ((word (alternate c.a.q) - word c.a.q.connections)) := by
  let m115 := t
  have l115 : Live c p s m115 115 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p115_2 : m115.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m115,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have ok115 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value115 : loadWord p m115 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m115,kept_view,store_view e]
    exact h.saved.state
  let m116 := advanceRegister c.base 115 m115 .x10 (c.a.state)
  obtain ⟨h115,l116⟩ := l115.load (j:=116) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok115 (e.readAligned _ _ ok115) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p115_2)) value115 put10 rfl (by decide) rfl
  have r115 : Recorded c (event c.base 115 (some (c.frame+16,8))) m115 m116 := by
    apply h115.recorded
    change event c.base 115 ((m115.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p115_2]; rfl
  have p116_2 : m116.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m116,m115,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have ok116 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value116 : loadWord p m116 (c.frame+56) = c.a.peer := by
    rw [readView]
    simp only [m116,m115,kept_view,store_view e]
    exact val114
  let m117 := advanceRegister c.base 116 m116 .x14 (c.a.peer)
  obtain ⟨h116,l117⟩ := l116.load (j:=117) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.peer) e
    (.Regidx 2) (.Regidx 14) 56 .x14 id rfl ok116 (e.readAligned _ _ ok116) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p116_2)) value116 put14 rfl (by decide) rfl
  have r116 : Recorded c (event c.base 116 (some (c.frame+56,8))) m116 m117 := by
    apply h116.recorded
    change event c.base 116 ((m116.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p116_2]; rfl
  have p117_10 : m117.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m117,m116,m115,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have ok117 : c.access (c.a.state+1296) 8 := ⟨rfl,(.inr (.config 1296 (by decide) (by decide)))⟩
  have value117 : loadWord p m117 (c.a.state+1296) = word c.a.q.connections := by
    rw [readView]
    simp only [m117,m116,m115,kept_view,store_view e]
    exact val115
  let m118 := advanceRegister c.base 117 m117 .x15 (word c.a.q.connections)
  obtain ⟨h117,l118⟩ := l117.load (j:=118) (ptr:=c.a.state) (a:=c.a.state+1296) (word:=word c.a.q.connections) e
    (.Regidx 10) (.Regidx 15) 1296 .x15 id rfl ok117 (e.readAligned _ _ ok117) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p117_10)) value117 put15 rfl (by decide) rfl
  have r117 : Recorded c (event c.base 117 (some (c.a.state+1296,8))) m117 m118 := by
    apply h117.recorded
    change event c.base 117 ((m117.regs.get? .x10).map fun a => (a+1296#64,8)) = _
    rw [p117_10]; rfl
  have p118_13 : m118.regs.get? .x13 = some (word (alternate c.a.q)) := by
    simp (disch := decide) only [m118,m117,m116,m115,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have ex118 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 118 m118) _ (.Regidx 13) (.Regidx 16) .ADDI (word (alternate c.a.q)) 0
    (reg13 _ _ ((prepare_read (by decide)).trans p118_13)) (put16 _ _)
  have same118 : BehaviourPenalty.RISCV64.immediateResult .ADDI (word (alternate c.a.q)) 0 = word (alternate c.a.q) := by
    change word (alternate c.a.q) + 0#64 = _
    simp
  rw [same118] at ex118
  let m119 := advanceRegister c.base 118 m118 .x16 (word (alternate c.a.q))
  obtain ⟨h118,l119⟩ := l118.writeReg (j:=119) e .x16 (word (alternate c.a.q)) rfl (by decide) rfl ex118
  have r118 : Recorded c (event c.base 118) m118 m119 := h118.recorded rfl
  have p119_16 : m119.regs.get? .x16 = some (word (alternate c.a.q)) := by
    simp (disch := decide) only [m119,m118,m117,m116,m115,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have p119_15 : m119.regs.get? .x15 = some (word c.a.q.connections) := by
    simp (disch := decide) only [m119,m118,m117,m116,m115,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]
  have ex119 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 119 m119) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .SUB (word (alternate c.a.q)) (word c.a.q.connections)
    (reg16 _ _ ((prepare_read (by decide)).trans p119_16)) (reg15 _ _ ((prepare_read (by decide)).trans p119_15)) (put16 _ _)
  let m120 := advanceRegister c.base 119 m119 .x16 ((word (alternate c.a.q) - word c.a.q.connections))
  obtain ⟨h119,l120⟩ := l119.writeReg (j:=120) e .x16 ((word (alternate c.a.q) - word c.a.q.connections)) rfl (by decide) rfl ex119
  have r119 : Recorded c (event c.base 119) m119 m120 := h119.recorded rfl
  have fr116 : Same c p s m116 := Same.advance h.frame c.base 115 .x10 (c.a.state)
  have fr117 : Same c p s m117 := Same.advance fr116 c.base 116 .x14 (c.a.peer)
  have fr118 : Same c p s m118 := Same.advance fr117 c.base 117 .x15 (word c.a.q.connections)
  have fr119 : Same c p s m119 := Same.advance fr118 c.base 118 .x16 (word (alternate c.a.q))
  have fr120 : Same c p s m120 := Same.advance fr119 c.base 119 .x16 ((word (alternate c.a.q) - word c.a.q.connections))
  have mem : view p m120 = (view p t) := by
    simp only [m120,m119,m118,m117,m116,m115,kept_view,store_view e]
  have saved : Slots c s (view p m120) := by
    simp only [mem]
    exact h.saved
  refine ⟨m120,(r115 (r116 (r117 (r118 (r119 (.done _)))))),⟨⟨l120.stable,fr120,saved⟩,l120.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m120,m119,m118,m117,m116,m115,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in3]


end Libp2p.ConnTeardown.RISCV64
