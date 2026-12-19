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
theorem commitIndex (e : Boundary c p s) (bound : c.a.q.peer ≠ -1)
    (h : At c p s t (c.base+508))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (word (alternate c.a.q)))
    (in4 : t.regs.get? .x14 = some (c.a.peer))
    (in6 : t.regs.get? .x16 = some (word (newIndex c.a.q))) :
    ∃ u, Segment c.base c.caller t (commitIndexEvents c) u ∧ At c p s u (c.base+516) ∧
      (view p u) = ((view p t).write64 (c.a.peer+8) (word (newIndex c.a.q))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some ((word (alternate c.a.q) + c.a.state)) ∧
      u.regs.get? .x14 = some (c.a.peer) := by
  let m127 := t
  have l127 : Live c p s m127 127 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p127_14 : m127.regs.get? .x14 = some (c.a.peer) := by
    simp (disch := decide) only [m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]
  have p127_16 : m127.regs.get? .x16 = some (word (newIndex c.a.q)) := by
    simp (disch := decide) only [m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]
  have ok127 : c.writable (c.a.peer+8) := (.inr (.peerField bound 8 (by decide) (by decide)))
  let m128 := storeAdvanced p c.base 127 m127 (c.a.peer+8) (word (newIndex c.a.q))
  obtain ⟨h127,l128⟩ := l127.store (j:=128) (ptr:=c.a.peer) (a:=c.a.peer+8) (word:=word (newIndex c.a.q)) e
    (.Regidx 16) (.Regidx 14) 8 rfl ok127 (e.writeAligned _ ok127) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p127_14)) (reg16 _ _ ((prepare_read (by decide)).trans p127_16)) rfl
  have r127 : Recorded c (event c.base 127 (some (c.a.peer+8,8))) m127 m128 := by
    apply h127.recorded
    change event c.base 127 ((m127.regs.get? .x14).map fun a => (a+8#64,8)) = _
    rw [p127_14]; rfl
  have p128_13 : m128.regs.get? .x13 = some (word (alternate c.a.q)) := by
    simp (disch := decide) only [m128,m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]
  have p128_10 : m128.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m128,m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]
  have ex128 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 128 m128) _ (.Regidx 13) (.Regidx 10) (.Regidx 13) .ADD (word (alternate c.a.q)) (c.a.state)
    (reg13 _ _ ((prepare_read (by decide)).trans p128_13)) (reg10 _ _ ((prepare_read (by decide)).trans p128_10)) (put13 _ _)
  let m129 := advanceRegister c.base 128 m128 .x13 ((word (alternate c.a.q) + c.a.state))
  obtain ⟨h128,l129⟩ := l128.writeReg (j:=129) e .x13 ((word (alternate c.a.q) + c.a.state)) rfl (by decide) rfl ex128
  have r128 : Recorded c (event c.base 128) m128 m129 := h128.recorded rfl
  have fr128 : Same c p s m128 := store_frame e h.frame ok127
  have fr129 : Same c p s m129 := Same.advance fr128 c.base 128 .x13 ((word (alternate c.a.q) + c.a.state))
  have mem : view p m129 = ((view p t).write64 (c.a.peer+8) (word (newIndex c.a.q))) := by
    simp only [m129,m128,m127,kept_view,store_view e]
  have saved : Slots c s (view p m129) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.peerField bound 8 (by decide) (by decide)) (word (newIndex c.a.q)))
  refine ⟨m129,(r127 (r128 (.done _))),⟨⟨l129.stable,fr129,saved⟩,l129.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m129,m128,m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]

theorem directionBits (e : Boundary c p s) (bound : c.a.q.peer ≠ -1) (hit : alternate c.a.q ≠ 0)
    (h : At c p s t (c.base+516))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.other))
    (in4 : t.regs.get? .x14 = some (c.a.peer))
    (val124 : (view p t).read64 (c.a.other+8) = c.a.q.replacement.flags)
    (val126 : (view p t).read64 (c.a.peer+72) = c.a.q.peerFlags) :
    ∃ u, Segment c.base c.caller t (directionBitsEvents c) u ∧ At c p s u (c.base+536) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.other) ∧
      u.regs.get? .x14 = some (c.a.peer) ∧
      u.regs.get? .x16 = some (((c.a.q.peerFlags &&& (-2)) ||| (c.a.q.replacement.flags &&& 1))) := by
  let m129 := t
  have l129 : Live c p s m129 129 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p129_13 : m129.regs.get? .x13 = some (c.a.other) := by
    simp (disch := decide) only [m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok129 : c.access (c.a.other+8) 8 := ⟨rfl,(.inr (.alternateField hit 8 (by decide) (by decide)))⟩
  have value129 : loadWord p m129 (c.a.other+8) = c.a.q.replacement.flags := by
    rw [readView]
    simp only [m129,kept_view,store_view e]
    exact val124
  let m130 := advanceRegister c.base 129 m129 .x15 (c.a.q.replacement.flags)
  obtain ⟨h129,l130⟩ := l129.load (j:=130) (ptr:=c.a.other) (a:=c.a.other+8) (word:=c.a.q.replacement.flags) e
    (.Regidx 13) (.Regidx 15) 8 .x15 id rfl ok129 (e.readAligned _ _ ok129) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p129_13)) value129 put15 rfl (by decide) rfl
  have r129 : Recorded c (event c.base 129 (some (c.a.other+8,8))) m129 m130 := by
    apply h129.recorded
    change event c.base 129 ((m129.regs.get? .x13).map fun a => (a+8#64,8)) = _
    rw [p129_13]; rfl
  have p130_15 : m130.regs.get? .x15 = some (c.a.q.replacement.flags) := by
    simp (disch := decide) only [m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ex130 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 130 m130) _ (.Regidx 15) (.Regidx 15) .ANDI (c.a.q.replacement.flags) 1
    (reg15 _ _ ((prepare_read (by decide)).trans p130_15)) (put15 _ _)
  let m131 := advanceRegister c.base 130 m130 .x15 ((c.a.q.replacement.flags &&& 1))
  obtain ⟨h130,l131⟩ := l130.writeReg (j:=131) e .x15 ((c.a.q.replacement.flags &&& 1)) rfl (by decide) rfl ex130
  have r130 : Recorded c (event c.base 130) m130 m131 := h130.recorded rfl
  have p131_14 : m131.regs.get? .x14 = some (c.a.peer) := by
    simp (disch := decide) only [m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok131 : c.access (c.a.peer+72) 8 := ⟨rfl,(.inr (.peerField bound 72 (by decide) (by decide)))⟩
  have value131 : loadWord p m131 (c.a.peer+72) = c.a.q.peerFlags := by
    rw [readView]
    simp only [m131,m130,m129,kept_view,store_view e]
    exact val126
  let m132 := advanceRegister c.base 131 m131 .x16 (c.a.q.peerFlags)
  obtain ⟨h131,l132⟩ := l131.load (j:=132) (ptr:=c.a.peer) (a:=c.a.peer+72) (word:=c.a.q.peerFlags) e
    (.Regidx 14) (.Regidx 16) 72 .x16 id rfl ok131 (e.readAligned _ _ ok131) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p131_14)) value131 put16 rfl (by decide) rfl
  have r131 : Recorded c (event c.base 131 (some (c.a.peer+72,8))) m131 m132 := by
    apply h131.recorded
    change event c.base 131 ((m131.regs.get? .x14).map fun a => (a+72#64,8)) = _
    rw [p131_14]; rfl
  have p132_16 : m132.regs.get? .x16 = some (c.a.q.peerFlags) := by
    simp (disch := decide) only [m132,m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ex132 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 132 m132) _ (.Regidx 16) (.Regidx 16) .ANDI (c.a.q.peerFlags) 4094
    (reg16 _ _ ((prepare_read (by decide)).trans p132_16)) (put16 _ _)
  let m133 := advanceRegister c.base 132 m132 .x16 ((c.a.q.peerFlags &&& (-2)))
  obtain ⟨h132,l133⟩ := l132.writeReg (j:=133) e .x16 ((c.a.q.peerFlags &&& (-2))) rfl (by decide) rfl ex132
  have r132 : Recorded c (event c.base 132) m132 m133 := h132.recorded rfl
  have p133_16 : m133.regs.get? .x16 = some ((c.a.q.peerFlags &&& (-2))) := by
    simp (disch := decide) only [m133,m132,m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p133_15 : m133.regs.get? .x15 = some ((c.a.q.replacement.flags &&& 1)) := by
    simp (disch := decide) only [m133,m132,m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ex133 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 133 m133) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .OR ((c.a.q.peerFlags &&& (-2))) ((c.a.q.replacement.flags &&& 1))
    (reg16 _ _ ((prepare_read (by decide)).trans p133_16)) (reg15 _ _ ((prepare_read (by decide)).trans p133_15)) (put16 _ _)
  let m134 := advanceRegister c.base 133 m133 .x16 (((c.a.q.peerFlags &&& (-2)) ||| (c.a.q.replacement.flags &&& 1)))
  obtain ⟨h133,l134⟩ := l133.writeReg (j:=134) e .x16 (((c.a.q.peerFlags &&& (-2)) ||| (c.a.q.replacement.flags &&& 1))) rfl (by decide) rfl ex133
  have r133 : Recorded c (event c.base 133) m133 m134 := h133.recorded rfl
  have fr130 : Same c p s m130 := Same.advance h.frame c.base 129 .x15 (c.a.q.replacement.flags)
  have fr131 : Same c p s m131 := Same.advance fr130 c.base 130 .x15 ((c.a.q.replacement.flags &&& 1))
  have fr132 : Same c p s m132 := Same.advance fr131 c.base 131 .x16 (c.a.q.peerFlags)
  have fr133 : Same c p s m133 := Same.advance fr132 c.base 132 .x16 ((c.a.q.peerFlags &&& (-2)))
  have fr134 : Same c p s m134 := Same.advance fr133 c.base 133 .x16 (((c.a.q.peerFlags &&& (-2)) ||| (c.a.q.replacement.flags &&& 1)))
  have mem : view p m134 = (view p t) := by
    simp only [m134,m133,m132,m131,m130,m129,kept_view,store_view e]
  have saved : Slots c s (view p m134) := by
    simp only [mem]
    exact h.saved
  refine ⟨m134,(r129 (r130 (r131 (r132 (r133 (.done _)))))),⟨⟨l134.stable,fr134,saved⟩,l134.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m134,m133,m132,m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]

theorem commitFlags (e : Boundary c p s) (bound : c.a.q.peer ≠ -1)
    (h : At c p s t (c.base+536))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.other))
    (in4 : t.regs.get? .x14 = some (c.a.peer))
    (in6 : t.regs.get? .x16 = some (direction c.a.q)) :
    ∃ u, Segment c.base c.caller t (commitFlagsEvents c) u ∧ At c p s u (c.base+540) ∧
      (view p u) = ((view p t).write64 (c.a.peer+72) (direction c.a.q)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.other) ∧
      u.regs.get? .x14 = some (c.a.peer) := by
  let m134 := t
  have l134 : Live c p s m134 134 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p134_14 : m134.regs.get? .x14 = some (c.a.peer) := by
    simp (disch := decide) only [m134,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]
  have p134_16 : m134.regs.get? .x16 = some (direction c.a.q) := by
    simp (disch := decide) only [m134,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]
  have ok134 : c.writable (c.a.peer+72) := (.inr (.peerField bound 72 (by decide) (by decide)))
  let m135 := storeAdvanced p c.base 134 m134 (c.a.peer+72) (direction c.a.q)
  obtain ⟨h134,l135⟩ := l134.store (j:=135) (ptr:=c.a.peer) (a:=c.a.peer+72) (word:=direction c.a.q) e
    (.Regidx 16) (.Regidx 14) 72 rfl ok134 (e.writeAligned _ ok134) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p134_14)) (reg16 _ _ ((prepare_read (by decide)).trans p134_16)) rfl
  have r134 : Recorded c (event c.base 134 (some (c.a.peer+72,8))) m134 m135 := by
    apply h134.recorded
    change event c.base 134 ((m134.regs.get? .x14).map fun a => (a+72#64,8)) = _
    rw [p134_14]; rfl
  have fr135 : Same c p s m135 := store_frame e h.frame ok134
  have mem : view p m135 = ((view p t).write64 (c.a.peer+72) (direction c.a.q)) := by
    simp only [m135,m134,kept_view,store_view e]
  have saved : Slots c s (view p m135) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.peerField bound 72 (by decide) (by decide)) (direction c.a.q))
  refine ⟨m135,(r134 (.done _)),⟨⟨l135.stable,fr135,saved⟩,l135.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m135,m134,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]

theorem addressLo (e : Boundary c p s) (bound : c.a.q.peer ≠ -1) (hit : alternate c.a.q ≠ 0)
    (h : At c p s t (c.base+540))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.other))
    (in4 : t.regs.get? .x14 = some (c.a.peer))
    (val130 : (view p t).read64 (c.a.other+48) = c.a.q.replacement.ipLow) :
    ∃ u, Segment c.base c.caller t (addressLoEvents c) u ∧ At c p s u (c.base+548) ∧
      (view p u) = ((view p t).write64 (c.a.peer+96) (c.a.q.replacement.ipLow)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.other) ∧
      u.regs.get? .x14 = some (c.a.peer) := by
  let m135 := t
  have l135 : Live c p s m135 135 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p135_13 : m135.regs.get? .x13 = some (c.a.other) := by
    simp (disch := decide) only [m135,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok135 : c.access (c.a.other+48) 8 := ⟨rfl,(.inr (.alternateField hit 48 (by decide) (by decide)))⟩
  have value135 : loadWord p m135 (c.a.other+48) = c.a.q.replacement.ipLow := by
    rw [readView]
    simp only [m135,kept_view,store_view e]
    exact val130
  let m136 := advanceRegister c.base 135 m135 .x15 (c.a.q.replacement.ipLow)
  obtain ⟨h135,l136⟩ := l135.load (j:=136) (ptr:=c.a.other) (a:=c.a.other+48) (word:=c.a.q.replacement.ipLow) e
    (.Regidx 13) (.Regidx 15) 48 .x15 id rfl ok135 (e.readAligned _ _ ok135) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p135_13)) value135 put15 rfl (by decide) rfl
  have r135 : Recorded c (event c.base 135 (some (c.a.other+48,8))) m135 m136 := by
    apply h135.recorded
    change event c.base 135 ((m135.regs.get? .x13).map fun a => (a+48#64,8)) = _
    rw [p135_13]; rfl
  have p136_14 : m136.regs.get? .x14 = some (c.a.peer) := by
    simp (disch := decide) only [m136,m135,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p136_15 : m136.regs.get? .x15 = some (c.a.q.replacement.ipLow) := by
    simp (disch := decide) only [m136,m135,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok136 : c.writable (c.a.peer+96) := (.inr (.peerField bound 96 (by decide) (by decide)))
  let m137 := storeAdvanced p c.base 136 m136 (c.a.peer+96) (c.a.q.replacement.ipLow)
  obtain ⟨h136,l137⟩ := l136.store (j:=137) (ptr:=c.a.peer) (a:=c.a.peer+96) (word:=c.a.q.replacement.ipLow) e
    (.Regidx 15) (.Regidx 14) 96 rfl ok136 (e.writeAligned _ ok136) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p136_14)) (reg15 _ _ ((prepare_read (by decide)).trans p136_15)) rfl
  have r136 : Recorded c (event c.base 136 (some (c.a.peer+96,8))) m136 m137 := by
    apply h136.recorded
    change event c.base 136 ((m136.regs.get? .x14).map fun a => (a+96#64,8)) = _
    rw [p136_14]; rfl
  have fr136 : Same c p s m136 := Same.advance h.frame c.base 135 .x15 (c.a.q.replacement.ipLow)
  have fr137 : Same c p s m137 := store_frame e fr136 ok136
  have mem : view p m137 = ((view p t).write64 (c.a.peer+96) (c.a.q.replacement.ipLow)) := by
    simp only [m137,m136,m135,kept_view,store_view e]
  have saved : Slots c s (view p m137) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.peerField bound 96 (by decide) (by decide)) (c.a.q.replacement.ipLow))
  refine ⟨m137,(r135 (r136 (.done _))),⟨⟨l137.stable,fr137,saved⟩,l137.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m137,m136,m135,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]

theorem addressHi (e : Boundary c p s) (bound : c.a.q.peer ≠ -1) (hit : alternate c.a.q ≠ 0)
    (h : At c p s t (c.base+548))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.other))
    (in4 : t.regs.get? .x14 = some (c.a.peer))
    (val132 : (view p t).read64 (c.a.other+56) = c.a.q.replacement.ipHigh) :
    ∃ u, Segment c.base c.caller t (addressHiEvents c) u ∧ At c p s u (c.base+556) ∧
      (view p u) = ((view p t).write64 (c.a.peer+104) (c.a.q.replacement.ipHigh)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.other) ∧
      u.regs.get? .x14 = some (c.a.peer) := by
  let m137 := t
  have l137 : Live c p s m137 137 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p137_13 : m137.regs.get? .x13 = some (c.a.other) := by
    simp (disch := decide) only [m137,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok137 : c.access (c.a.other+56) 8 := ⟨rfl,(.inr (.alternateField hit 56 (by decide) (by decide)))⟩
  have value137 : loadWord p m137 (c.a.other+56) = c.a.q.replacement.ipHigh := by
    rw [readView]
    simp only [m137,kept_view,store_view e]
    exact val132
  let m138 := advanceRegister c.base 137 m137 .x15 (c.a.q.replacement.ipHigh)
  obtain ⟨h137,l138⟩ := l137.load (j:=138) (ptr:=c.a.other) (a:=c.a.other+56) (word:=c.a.q.replacement.ipHigh) e
    (.Regidx 13) (.Regidx 15) 56 .x15 id rfl ok137 (e.readAligned _ _ ok137) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p137_13)) value137 put15 rfl (by decide) rfl
  have r137 : Recorded c (event c.base 137 (some (c.a.other+56,8))) m137 m138 := by
    apply h137.recorded
    change event c.base 137 ((m137.regs.get? .x13).map fun a => (a+56#64,8)) = _
    rw [p137_13]; rfl
  have p138_14 : m138.regs.get? .x14 = some (c.a.peer) := by
    simp (disch := decide) only [m138,m137,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p138_15 : m138.regs.get? .x15 = some (c.a.q.replacement.ipHigh) := by
    simp (disch := decide) only [m138,m137,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok138 : c.writable (c.a.peer+104) := (.inr (.peerField bound 104 (by decide) (by decide)))
  let m139 := storeAdvanced p c.base 138 m138 (c.a.peer+104) (c.a.q.replacement.ipHigh)
  obtain ⟨h138,l139⟩ := l138.store (j:=139) (ptr:=c.a.peer) (a:=c.a.peer+104) (word:=c.a.q.replacement.ipHigh) e
    (.Regidx 15) (.Regidx 14) 104 rfl ok138 (e.writeAligned _ ok138) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p138_14)) (reg15 _ _ ((prepare_read (by decide)).trans p138_15)) rfl
  have r138 : Recorded c (event c.base 138 (some (c.a.peer+104,8))) m138 m139 := by
    apply h138.recorded
    change event c.base 138 ((m138.regs.get? .x14).map fun a => (a+104#64,8)) = _
    rw [p138_14]; rfl
  have fr138 : Same c p s m138 := Same.advance h.frame c.base 137 .x15 (c.a.q.replacement.ipHigh)
  have fr139 : Same c p s m139 := store_frame e fr138 ok138
  have mem : view p m139 = ((view p t).write64 (c.a.peer+104) (c.a.q.replacement.ipHigh)) := by
    simp only [m139,m138,m137,kept_view,store_view e]
  have saved : Slots c s (view p m139) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.peerField bound 104 (by decide) (by decide)) (c.a.q.replacement.ipHigh))
  refine ⟨m139,(r137 (r138 (.done _))),⟨⟨l139.stable,fr139,saved⟩,l139.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m139,m138,m137,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]

theorem addressFamily (e : Boundary c p s) (bound : c.a.q.peer ≠ -1) (hit : alternate c.a.q ≠ 0)
    (h : At c p s t (c.base+556))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.other))
    (in4 : t.regs.get? .x14 = some (c.a.peer))
    (val134 : (view p t).read64 (c.a.other+32) = c.a.q.replacement.family) :
    ∃ u, Segment c.base c.caller t (addressFamilyEvents c) u ∧ At c p s u (c.base+564) ∧
      (view p u) = ((view p t).write64 (c.a.peer+112) (c.a.q.replacement.family)) ∧
      u.regs.get? .x10 = some (c.a.state) := by
  let m139 := t
  have l139 : Live c p s m139 139 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p139_13 : m139.regs.get? .x13 = some (c.a.other) := by
    simp (disch := decide) only [m139,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok139 : c.access (c.a.other+32) 8 := ⟨rfl,(.inr (.alternateField hit 32 (by decide) (by decide)))⟩
  have value139 : loadWord p m139 (c.a.other+32) = c.a.q.replacement.family := by
    rw [readView]
    simp only [m139,kept_view,store_view e]
    exact val134
  let m140 := advanceRegister c.base 139 m139 .x15 (c.a.q.replacement.family)
  obtain ⟨h139,l140⟩ := l139.load (j:=140) (ptr:=c.a.other) (a:=c.a.other+32) (word:=c.a.q.replacement.family) e
    (.Regidx 13) (.Regidx 15) 32 .x15 id rfl ok139 (e.readAligned _ _ ok139) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p139_13)) value139 put15 rfl (by decide) rfl
  have r139 : Recorded c (event c.base 139 (some (c.a.other+32,8))) m139 m140 := by
    apply h139.recorded
    change event c.base 139 ((m139.regs.get? .x13).map fun a => (a+32#64,8)) = _
    rw [p139_13]; rfl
  have p140_14 : m140.regs.get? .x14 = some (c.a.peer) := by
    simp (disch := decide) only [m140,m139,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p140_15 : m140.regs.get? .x15 = some (c.a.q.replacement.family) := by
    simp (disch := decide) only [m140,m139,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok140 : c.writable (c.a.peer+112) := (.inr (.peerField bound 112 (by decide) (by decide)))
  let m141 := storeAdvanced p c.base 140 m140 (c.a.peer+112) (c.a.q.replacement.family)
  obtain ⟨h140,l141⟩ := l140.store (j:=141) (ptr:=c.a.peer) (a:=c.a.peer+112) (word:=c.a.q.replacement.family) e
    (.Regidx 15) (.Regidx 14) 112 rfl ok140 (e.writeAligned _ ok140) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p140_14)) (reg15 _ _ ((prepare_read (by decide)).trans p140_15)) rfl
  have r140 : Recorded c (event c.base 140 (some (c.a.peer+112,8))) m140 m141 := by
    apply h140.recorded
    change event c.base 140 ((m140.regs.get? .x14).map fun a => (a+112#64,8)) = _
    rw [p140_14]; rfl
  have fr140 : Same c p s m140 := Same.advance h.frame c.base 139 .x15 (c.a.q.replacement.family)
  have fr141 : Same c p s m141 := store_frame e fr140 ok140
  have mem : view p m141 = ((view p t).write64 (c.a.peer+112) (c.a.q.replacement.family)) := by
    simp only [m141,m140,m139,kept_view,store_view e]
  have saved : Slots c s (view p m141) := by
    simp only [mem]
    exact (Slots.edit e h.saved (.peerField bound 112 (by decide) (by decide)) (c.a.q.replacement.family))
  refine ⟨m141,(r139 (r140 (.done _))),⟨⟨l141.stable,fr141,saved⟩,l141.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m141,m140,m139,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]

theorem restartArgs (e : Boundary c p s)
    (h : At c p s t (c.base+564))
    (in0 : t.regs.get? .x10 = some (c.a.state)) :
    ∃ u, Segment c.base c.caller t (restartArgsEvents c) u ∧ At c p s u (c.base+568) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+64) := by
  let m141 := t
  have l141 : Live c p s m141 141 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p141_2 : m141.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex141 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 141 m141) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p141_2)) (put11 _ _)
  let m142 := advanceRegister c.base 141 m141 .x11 (c.frame+64)
  obtain ⟨h141,l142⟩ := l141.writeReg (j:=142) e .x11 (c.frame+64) rfl (by decide) rfl ex141
  have r141 : Recorded c (event c.base 141) m141 m142 := h141.recorded rfl
  have fr142 : Same c p s m142 := Same.advance h.frame c.base 141 .x11 (c.frame+64)
  have mem : view p m142 = (view p t) := by
    simp only [m142,m141,kept_view,store_view e]
  have saved : Slots c s (view p m142) := by
    simp only [mem]
    exact h.saved
  refine ⟨m142,(r141 (.done _)),⟨⟨l142.stable,fr142,saved⟩,l142.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


end Libp2p.ConnTeardown.RISCV64
