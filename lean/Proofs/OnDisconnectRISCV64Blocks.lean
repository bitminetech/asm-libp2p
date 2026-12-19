import Models.OnDisconnectRISCV64Events
import Proofs.OnDisconnectRISCV64Scratch
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem preparePeer (e : Boundary c p s)
    (h : At c p s t (c.base+24))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input)) :
    ∃ u, Segment c.base c.caller t (preparePeerEvents c) u ∧ At c p s u (c.base+28) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x12 = some (c.frame+48) := by
  let m6 := t
  have l6 : Live c p s m6 6 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p6_2 : m6.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex6 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 6 m6) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 48
    (read_x2 _ _ ((prepare_read (by decide)).trans p6_2)) (put12 _ _)
  let m7 := advanceRegister c.base 6 m6 .x12 (c.frame+48)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x12 (c.frame+48) rfl (by decide) rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have fr7 : Same c p s m7 := Same.advance h.frame c.base 6 .x12 (c.frame+48)
  have mem : view p m7 = (view p t) := by
    simp only [m7,m6,kept_view,store_view e]
  have saved : Slots c s (view p m7) := by
    simp only [mem]
    exact h.saved
  refine ⟨m7,(r6 (.done _)),⟨⟨l7.stable,fr7,saved⟩,l7.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]


theorem readPeer (e : Boundary c p s)
    (h : At c p s t (c.base+32))
    (val6 : (view p t).read64 (c.frame+48) = word (lookup c.a.q)) :
    ∃ u, Segment c.base c.caller t (readPeerEvents c) u ∧ At c p s u (c.base+36) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (word (lookup c.a.q)) := by
  let m8 := t
  have l8 : Live c p s m8 8 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p8_2 : m8.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok8 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value8 : loadWord p m8 (c.frame+48) = word (lookup c.a.q) := by
    rw [readView]
    simp only [m8,kept_view,store_view e]
    exact val6
  let m9 := advanceRegister c.base 8 m8 .x14 (word (lookup c.a.q))
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.frame) (a:=c.frame+48) (word:=word (lookup c.a.q)) e
    (.Regidx 2) (.Regidx 14) 48 .x14 id rfl ok8 (e.readAligned _ _ ok8) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p8_2)) value8 put14 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.frame+48,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p8_2]; rfl
  have fr9 : Same c p s m9 := Same.advance h.frame c.base 8 .x14 (word (lookup c.a.q))
  have mem : view p m9 = (view p t) := by
    simp only [m9,m8,kept_view,store_view e]
  have saved : Slots c s (view p m9) := by
    simp only [mem]
    exact h.saved
  refine ⟨m9,(r8 (.done _)),⟨⟨l9.stable,fr9,saved⟩,l9.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem getPeer (e : Boundary c p s)
    (h : At c p s t (c.base+40))
    (in4 : t.regs.get? .x14 = some (word (lookup c.a.q))) :
    ∃ u, Segment c.base c.caller t (getPeerEvents c) u ∧ At c p s u (c.base+48) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (c.a.peer) := by
  have addr : word (lookup c.a.q) + c.a.state = c.a.peer := BitVec.add_comm _ _
  let m10 := t
  have l10 : Live c p s m10 10 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p10_2 : m10.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok10 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value10 : loadWord p m10 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m10,kept_view,store_view e]
    exact h.saved.state
  let m11 := advanceRegister c.base 10 m10 .x10 (c.a.state)
  obtain ⟨h10,l11⟩ := l10.load (j:=11) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok10 (e.readAligned _ _ ok10) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p10_2)) value10 put10 rfl (by decide) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame+16,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p10_2]; rfl
  have p11_14 : m11.regs.get? .x14 = some (word (lookup c.a.q)) := by
    simp (disch := decide) only [m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p11_10 : m11.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex11 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 11 m11) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word (lookup c.a.q)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p11_14)) (reg10 _ _ ((prepare_read (by decide)).trans p11_10)) (put14 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex11
  let m12 := advanceRegister c.base 11 m11 .x14 (c.a.peer)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x14 (c.a.peer) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have fr11 : Same c p s m11 := Same.advance h.frame c.base 10 .x10 (c.a.state)
  have fr12 : Same c p s m12 := Same.advance fr11 c.base 11 .x14 (c.a.peer)
  have mem : view p m12 = (view p t) := by
    simp only [m12,m11,m10,kept_view,store_view e]
  have saved : Slots c s (view p m12) := by
    simp only [mem]
    exact h.saved
  refine ⟨m12,(r10 (r11 (.done _))),⟨⟨l12.stable,fr12,saved⟩,l12.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m12,m11,m10,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem getPrimary (e : Boundary c p s) (found : lookup c.a.q ≠ 0)
    (h : At c p s t (c.base+48))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in4 : t.regs.get? .x14 = some (c.a.peer))
    (val10 : (view p t).read64 (c.a.peer+8) = word c.a.q.primary)
    (val13 : (view p t).read64 (c.a.state+1296) = word c.a.q.connections) :
    ∃ u, Segment c.base c.caller t (getPrimaryEvents c) u ∧ At c p s u (c.base+68) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (((word c.a.q.primary * (1680#64)) + word c.a.q.connections)) := by
  let m12 := t
  have l12 : Live c p s m12 12 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p12_14 : m12.regs.get? .x14 = some (c.a.peer) := by
    simp (disch := decide) only [m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ok12 : c.access (c.a.peer+8) 8 := ⟨rfl,(.inr (.primary found))⟩
  have value12 : loadWord p m12 (c.a.peer+8) = word c.a.q.primary := by
    rw [readView]
    simp only [m12,kept_view,store_view e]
    exact val10
  let m13 := advanceRegister c.base 12 m12 .x14 (word c.a.q.primary)
  obtain ⟨h12,l13⟩ := l12.load (j:=13) (ptr:=c.a.peer) (a:=c.a.peer+8) (word:=word c.a.q.primary) e
    (.Regidx 14) (.Regidx 14) 8 .x14 id rfl ok12 (e.readAligned _ _ ok12) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p12_14)) value12 put14 rfl (by decide) rfl
  have r12 : Recorded c (event c.base 12 (some (c.a.peer+8,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x14).map fun a => (a+8#64,8)) = _
    rw [p12_14]; rfl
  have ex13 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 13 m13) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 1680
    rfl (put15 _ _)
  let m14 := advanceRegister c.base 13 m13 .x15 ((1680#64))
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x15 ((1680#64)) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have p14_14 : m14.regs.get? .x14 = some (word c.a.q.primary) := by
    simp (disch := decide) only [m14,m13,m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have p14_15 : m14.regs.get? .x15 = some ((1680#64)) := by
    simp (disch := decide) only [m14,m13,m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex14 := ShellSize.RISCV64.execute_multiply (prepared c.base 14 m14) (.Regidx 14) (.Regidx 15) (.Regidx 14) _ _ _
    (reg14 _ _ ((prepare_read (by decide)).trans p14_14)) (reg15 _ _ ((prepare_read (by decide)).trans p14_15)) (put14 _ _)
  let m15 := advanceRegister c.base 14 m14 .x14 ((word c.a.q.primary * (1680#64)))
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x14 ((word c.a.q.primary * (1680#64))) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have p15_10 : m15.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m15,m14,m13,m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ok15 : c.access (c.a.state+1296) 8 := ⟨rfl,(.inr .table)⟩
  have value15 : loadWord p m15 (c.a.state+1296) = word c.a.q.connections := by
    rw [readView]
    simp only [m15,m14,m13,m12,kept_view,store_view e]
    exact val13
  let m16 := advanceRegister c.base 15 m15 .x15 (word c.a.q.connections)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.a.state) (a:=c.a.state+1296) (word:=word c.a.q.connections) e
    (.Regidx 10) (.Regidx 15) 1296 .x15 id rfl ok15 (e.readAligned _ _ ok15) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p15_10)) value15 put15 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.a.state+1296,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x10).map fun a => (a+1296#64,8)) = _
    rw [p15_10]; rfl
  have p16_14 : m16.regs.get? .x14 = some ((word c.a.q.primary * (1680#64))) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have p16_15 : m16.regs.get? .x15 = some (word c.a.q.connections) := by
    simp (disch := decide) only [m16,m15,m14,m13,m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex16 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 16 m16) _ (.Regidx 14) (.Regidx 15) (.Regidx 14) .ADD ((word c.a.q.primary * (1680#64))) (word c.a.q.connections)
    (reg14 _ _ ((prepare_read (by decide)).trans p16_14)) (reg15 _ _ ((prepare_read (by decide)).trans p16_15)) (put14 _ _)
  let m17 := advanceRegister c.base 16 m16 .x14 (((word c.a.q.primary * (1680#64)) + word c.a.q.connections))
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x14 (((word c.a.q.primary * (1680#64)) + word c.a.q.connections)) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have fr13 : Same c p s m13 := Same.advance h.frame c.base 12 .x14 (word c.a.q.primary)
  have fr14 : Same c p s m14 := Same.advance fr13 c.base 13 .x15 ((1680#64))
  have fr15 : Same c p s m15 := Same.advance fr14 c.base 14 .x14 ((word c.a.q.primary * (1680#64)))
  have fr16 : Same c p s m16 := Same.advance fr15 c.base 15 .x15 (word c.a.q.connections)
  have fr17 : Same c p s m17 := Same.advance fr16 c.base 16 .x14 (((word c.a.q.primary * (1680#64)) + word c.a.q.connections))
  have mem : view p m17 = (view p t) := by
    simp only [m17,m16,m15,m14,m13,m12,kept_view,store_view e]
  have saved : Slots c s (view p m17) := by
    simp only [mem]
    exact h.saved
  refine ⟨m17,(r12 (r13 (r14 (r15 (r16 (.done _)))))),⟨⟨l17.stable,fr17,saved⟩,l17.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m17,m16,m15,m14,m13,m12,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]


theorem savePrimary (e : Boundary c p s)
    (h : At c p s t (c.base+68))
    (in4 : t.regs.get? .x14 = some (x))
    (val17 : (view p t).read64 (c.a.input) = c.a.q.handle) :
    ∃ u, Segment c.base c.caller t (savePrimaryEvents c) u ∧ At c p s u (c.base+80) ∧
      (view p u) = ((view p t).write64 (c.frame+72) (x)) ∧
      u.regs.get? .x15 = some (c.a.q.handle) := by
  let m17 := t
  have l17 : Live c p s m17 17 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p17_2 : m17.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p17_14 : m17.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok17 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m18 := storeAdvanced p c.base 17 m17 (c.frame+72) (x)
  obtain ⟨h17,l18⟩ := l17.store (j:=18) (ptr:=c.frame) (a:=c.frame+72) (word:=x) e
    (.Regidx 14) (.Regidx 2) 72 rfl ok17 (e.writeAligned _ ok17) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p17_2)) (reg14 _ _ ((prepare_read (by decide)).trans p17_14)) rfl
  have r17 : Recorded c (event c.base 17 (some (c.frame+72,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p17_2]; rfl
  have p18_2 : m18.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m18,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok18 : c.access (c.frame+56) 8 := ⟨rfl,(.inl ⟨56,by decide,by decide,by decide,rfl⟩)⟩
  have value18 : loadWord p m18 (c.frame+56) = c.a.input := by
    rw [readView]
    simp only [m18,m17,kept_view,store_view e]
    rw [savedWord e _ (c.frame+72) (c.frame+56) _ ⟨72,by decide,by decide,by decide,rfl⟩ ⟨56,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.input
  let m19 := advanceRegister c.base 18 m18 .x11 (c.a.input)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.frame) (a:=c.frame+56) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 11) 56 .x11 id rfl ok18 (e.readAligned _ _ ok18) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p18_2)) value18 put11 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.frame+56,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p18_2]; rfl
  have p19_11 : m19.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok19 : c.access (c.a.input) 8 := ⟨rfl,(.inr .handle)⟩
  have value19 : loadWord p m19 (c.a.input) = c.a.q.handle := by
    rw [readView]
    simp only [m19,m18,m17,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.input) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry .handle hy)))]
    exact val17
  let m20 := advanceRegister c.base 19 m19 .x15 (c.a.q.handle)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.a.input) (a:=c.a.input) (word:=c.a.q.handle) e
    (.Regidx 11) (.Regidx 15) 0 .x15 id rfl ok19 (e.readAligned _ _ ok19) (by change c.a.input + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p19_11)) value19 put15 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.a.input,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p19_11]; simp
  have fr18 : Same c p s m18 := store_frame e h.frame ok17
  have fr19 : Same c p s m19 := Same.advance fr18 c.base 18 .x11 (c.a.input)
  have fr20 : Same c p s m20 := Same.advance fr19 c.base 19 .x15 (c.a.q.handle)
  have mem : view p m20 = ((view p t).write64 (c.frame+72) (x)) := by
    simp only [m20,m19,m18,m17,kept_view,store_view e]
  have saved : Slots c s (view p m20) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (x))
  refine ⟨m20,(r17 (r18 (r19 (.done _)))),⟨⟨l20.stable,fr20,saved⟩,l20.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m20,m19,m18,m17,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem setKey (e : Boundary c p s)
    (h : At c p s t (c.base+80))
    (in5 : t.regs.get? .x15 = some (x)) :
    ∃ u, Segment c.base c.caller t (setKeyEvents c) u ∧ At c p s u (c.base+100) ∧
      (view p u) = (((view p t).write64 (c.frame+64) (((x <<< 32) >>> 32))).write64 (c.frame+40) ((7#64))) := by
  let m20 := t
  have l20 : Live c p s m20 20 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p20_15 : m20.regs.get? .x15 = some (x) := by
    simp (disch := decide) only [m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ex20 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 20 m20) _ (.Regidx 15) (.Regidx 15) .SLLI (x) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p20_15)) (put15 _ _)
  let m21 := advanceRegister c.base 20 m20 .x15 ((x <<< 32))
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x15 ((x <<< 32)) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have p21_15 : m21.regs.get? .x15 = some ((x <<< 32)) := by
    simp (disch := decide) only [m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ex21 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 21 m21) _ (.Regidx 15) (.Regidx 15) .SRLI ((x <<< 32)) 32
    (reg15 _ _ ((prepare_read (by decide)).trans p21_15)) (put15 _ _)
  let m22 := advanceRegister c.base 21 m21 .x15 (((x <<< 32) >>> 32))
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x15 (((x <<< 32) >>> 32)) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have p22_2 : m22.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have p22_15 : m22.regs.get? .x15 = some (((x <<< 32) >>> 32)) := by
    simp (disch := decide) only [m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ok22 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m23 := storeAdvanced p c.base 22 m22 (c.frame+64) (((x <<< 32) >>> 32))
  obtain ⟨h22,l23⟩ := l22.store (j:=23) (ptr:=c.frame) (a:=c.frame+64) (word:=((x <<< 32) >>> 32)) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok22 (e.writeAligned _ ok22) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p22_2)) (reg15 _ _ ((prepare_read (by decide)).trans p22_15)) rfl
  have r22 : Recorded c (event c.base 22 (some (c.frame+64,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p22_2]; rfl
  have ex23 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 23 m23) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 7
    rfl (put15 _ _)
  let m24 := advanceRegister c.base 23 m23 .x15 ((7#64))
  obtain ⟨h23,l24⟩ := l23.writeReg (j:=24) e .x15 ((7#64)) rfl (by decide) rfl ex23
  have r23 : Recorded c (event c.base 23) m23 m24 := h23.recorded rfl
  have p24_2 : m24.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have p24_15 : m24.regs.get? .x15 = some ((7#64)) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ok24 : c.writable (c.frame+40) := (.inl ⟨40,by decide,by decide,by decide,rfl⟩)
  let m25 := storeAdvanced p c.base 24 m24 (c.frame+40) ((7#64))
  obtain ⟨h24,l25⟩ := l24.store (j:=25) (ptr:=c.frame) (a:=c.frame+40) (word:=(7#64)) e
    (.Regidx 15) (.Regidx 2) 40 rfl ok24 (e.writeAligned _ ok24) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p24_2)) (reg15 _ _ ((prepare_read (by decide)).trans p24_15)) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+40,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p24_2]; rfl
  have fr21 : Same c p s m21 := Same.advance h.frame c.base 20 .x15 ((x <<< 32))
  have fr22 : Same c p s m22 := Same.advance fr21 c.base 21 .x15 (((x <<< 32) >>> 32))
  have fr23 : Same c p s m23 := store_frame e fr22 ok22
  have fr24 : Same c p s m24 := Same.advance fr23 c.base 23 .x15 ((7#64))
  have fr25 : Same c p s m25 := store_frame e fr24 ok24
  have mem : view p m25 = (((view p t).write64 (c.frame+64) (((x <<< 32) >>> 32))).write64 (c.frame+40) ((7#64))) := by
    simp only [m25,m24,m23,m22,m21,m20,kept_view,store_view e]
  have saved : Slots c s (view p m25) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (((x <<< 32) >>> 32))) 40 (by decide) (by decide) (by decide) ((7#64)))
  refine ⟨m25,(r20 (r21 (r22 (r23 (r24 (.done _)))))),⟨⟨l25.stable,fr25,saved⟩,l25.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m25,m24,m23,m22,m21,m20,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem findArgs (e : Boundary c p s)
    (h : At c p s t (c.base+100)) :
    ∃ u, Segment c.base c.caller t (findArgsEvents c) u ∧ At c p s u (c.base+112) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+64) ∧
      u.regs.get? .x12 = some (c.frame+80) := by
  let m25 := t
  have l25 : Live c p s m25 25 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p25_2 : m25.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m25,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok25 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value25 : loadWord p m25 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m25,kept_view,store_view e]
    exact h.saved.state
  let m26 := advanceRegister c.base 25 m25 .x10 (c.a.state)
  obtain ⟨h25,l26⟩ := l25.load (j:=26) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok25 (e.readAligned _ _ ok25) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p25_2)) value25 put10 rfl (by decide) rfl
  have r25 : Recorded c (event c.base 25 (some (c.frame+16,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p25_2]; rfl
  have p26_2 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,m25,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex26 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 26 m26) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p26_2)) (put11 _ _)
  let m27 := advanceRegister c.base 26 m26 .x11 (c.frame+64)
  obtain ⟨h26,l27⟩ := l26.writeReg (j:=27) e .x11 (c.frame+64) rfl (by decide) rfl ex26
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  have p27_2 : m27.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m27,m26,m25,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex27 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 27 m27) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 80
    (read_x2 _ _ ((prepare_read (by decide)).trans p27_2)) (put12 _ _)
  let m28 := advanceRegister c.base 27 m27 .x12 (c.frame+80)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x12 (c.frame+80) rfl (by decide) rfl ex27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl
  have fr26 : Same c p s m26 := Same.advance h.frame c.base 25 .x10 (c.a.state)
  have fr27 : Same c p s m27 := Same.advance fr26 c.base 26 .x11 (c.frame+64)
  have fr28 : Same c p s m28 := Same.advance fr27 c.base 27 .x12 (c.frame+80)
  have mem : view p m28 = (view p t) := by
    simp only [m28,m27,m26,m25,kept_view,store_view e]
  have saved : Slots c s (view p m28) := by
    simp only [mem]
    exact h.saved
  refine ⟨m28,(r25 (r26 (r27 (.done _)))),⟨⟨l28.stable,fr28,saved⟩,l28.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m28,m27,m26,m25,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem readOther (e : Boundary c p s)
    (h : At c p s t (c.base+116))
    (val28 : (view p t).read64 (c.frame+80) = x) :
    ∃ u, Segment c.base c.caller t (readOtherEvents c) u ∧ At c p s u (c.base+120) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) := by
  let m29 := t
  have l29 : Live c p s m29 29 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p29_2 : m29.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m29,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok29 : c.access (c.frame+80) 8 := ⟨rfl,(.inl ⟨80,by decide,by decide,by decide,rfl⟩)⟩
  have value29 : loadWord p m29 (c.frame+80) = x := by
    rw [readView]
    simp only [m29,kept_view,store_view e]
    exact val28
  let m30 := advanceRegister c.base 29 m29 .x14 (x)
  obtain ⟨h29,l30⟩ := l29.load (j:=30) (ptr:=c.frame) (a:=c.frame+80) (word:=x) e
    (.Regidx 2) (.Regidx 14) 80 .x14 id rfl ok29 (e.readAligned _ _ ok29) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p29_2)) value29 put14 rfl (by decide) rfl
  have r29 : Recorded c (event c.base 29 (some (c.frame+80,8))) m29 m30 := by
    apply h29.recorded
    change event c.base 29 ((m29.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p29_2]; rfl
  have fr30 : Same c p s m30 := Same.advance h.frame c.base 29 .x14 (x)
  have mem : view p m30 = (view p t) := by
    simp only [m30,m29,kept_view,store_view e]
  have saved : Slots c s (view p m30) := by
    simp only [mem]
    exact h.saved
  refine ⟨m30,(r29 (.done _)),⟨⟨l30.stable,fr30,saved⟩,l30.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m30,m29,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem useFirst (e : Boundary c p s)
    (h : At c p s t (c.base+124))
    (val30 : (view p t).read64 (c.frame+72) = x) :
    ∃ u, Segment c.base c.caller t (useFirstEvents c) u ∧ At c p s u (c.base+128) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) := by
  let m31 := t
  have l31 : Live c p s m31 31 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p31_2 : m31.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m31,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok31 : c.access (c.frame+72) 8 := ⟨rfl,(.inl ⟨72,by decide,by decide,by decide,rfl⟩)⟩
  have value31 : loadWord p m31 (c.frame+72) = x := by
    rw [readView]
    simp only [m31,kept_view,store_view e]
    exact val30
  let m32 := advanceRegister c.base 31 m31 .x14 (x)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=c.frame) (a:=c.frame+72) (word:=x) e
    (.Regidx 2) (.Regidx 14) 72 .x14 id rfl ok31 (e.readAligned _ _ ok31) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p31_2)) value31 put14 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (c.frame+72,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p31_2]; rfl
  have fr32 : Same c p s m32 := Same.advance h.frame c.base 31 .x14 (x)
  have mem : view p m32 = (view p t) := by
    simp only [m32,m31,kept_view,store_view e]
  have saved : Slots c s (view p m32) := by
    simp only [mem]
    exact h.saved
  refine ⟨m32,(r31 (.done _)),⟨⟨l32.stable,fr32,saved⟩,l32.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m32,m31,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


theorem closeArgs (e : Boundary c p s)
    (h : At c p s t (c.base+128))
    (in4 : t.regs.get? .x14 = some (x)) :
    ∃ u, Segment c.base c.caller t (closeArgsEvents c) u ∧ At c p s u (c.base+148) ∧
      (view p u) = ((view p t).write64 (c.frame+48) (x)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+40) ∧
      u.regs.get? .x12 = some (c.a.actions) ∧
      u.regs.get? .x13 = some (c.a.now) := by
  let m32 := t
  have l32 : Live c p s m32 32 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p32_2 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p32_14 : m32.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m32,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok32 : c.writable (c.frame+48) := (.inl ⟨48,by decide,by decide,by decide,rfl⟩)
  let m33 := storeAdvanced p c.base 32 m32 (c.frame+48) (x)
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (ptr:=c.frame) (a:=c.frame+48) (word:=x) e
    (.Regidx 14) (.Regidx 2) 48 rfl ok32 (e.writeAligned _ ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p32_2)) (reg14 _ _ ((prepare_read (by decide)).trans p32_14)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+48,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p32_2]; rfl
  have p33_2 : m33.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m33,m32,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok33 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value33 : loadWord p m33 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m33,m32,kept_view,store_view e]
    rw [savedWord e _ (c.frame+48) (c.frame+16) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.state
  let m34 := advanceRegister c.base 33 m33 .x10 (c.a.state)
  obtain ⟨h33,l34⟩ := l33.load (j:=34) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok33 (e.readAligned _ _ ok33) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p33_2)) value33 put10 rfl (by decide) rfl
  have r33 : Recorded c (event c.base 33 (some (c.frame+16,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p33_2]; rfl
  have p34_2 : m34.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m34,m33,m32,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex34 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 34 m34) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 40
    (read_x2 _ _ ((prepare_read (by decide)).trans p34_2)) (put11 _ _)
  let m35 := advanceRegister c.base 34 m34 .x11 (c.frame+40)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x11 (c.frame+40) rfl (by decide) rfl ex34
  have r34 : Recorded c (event c.base 34) m34 m35 := h34.recorded rfl
  have p35_2 : m35.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m35,m34,m33,m32,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok35 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value35 : loadWord p m35 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m35,m34,m33,m32,kept_view,store_view e]
    rw [savedWord e _ (c.frame+48) (c.frame+24) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.actions
  let m36 := advanceRegister c.base 35 m35 .x12 (c.a.actions)
  obtain ⟨h35,l36⟩ := l35.load (j:=36) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 12) 24 .x12 id rfl ok35 (e.readAligned _ _ ok35) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p35_2)) value35 put12 rfl (by decide) rfl
  have r35 : Recorded c (event c.base 35 (some (c.frame+24,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p35_2]; rfl
  have p36_2 : m36.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m36,m35,m34,m33,m32,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok36 : c.access (c.frame+32) 8 := ⟨rfl,(.inl ⟨32,by decide,by decide,by decide,rfl⟩)⟩
  have value36 : loadWord p m36 (c.frame+32) = c.a.now := by
    rw [readView]
    simp only [m36,m35,m34,m33,m32,kept_view,store_view e]
    rw [savedWord e _ (c.frame+48) (c.frame+32) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.time
  let m37 := advanceRegister c.base 36 m36 .x13 (c.a.now)
  obtain ⟨h36,l37⟩ := l36.load (j:=37) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.now) e
    (.Regidx 2) (.Regidx 13) 32 .x13 id rfl ok36 (e.readAligned _ _ ok36) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p36_2)) value36 put13 rfl (by decide) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+32,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p36_2]; rfl
  have fr33 : Same c p s m33 := store_frame e h.frame ok32
  have fr34 : Same c p s m34 := Same.advance fr33 c.base 33 .x10 (c.a.state)
  have fr35 : Same c p s m35 := Same.advance fr34 c.base 34 .x11 (c.frame+40)
  have fr36 : Same c p s m36 := Same.advance fr35 c.base 35 .x12 (c.a.actions)
  have fr37 : Same c p s m37 := Same.advance fr36 c.base 36 .x13 (c.a.now)
  have mem : view p m37 = ((view p t).write64 (c.frame+48) (x)) := by
    simp only [m37,m36,m35,m34,m33,m32,kept_view,store_view e]
  have saved : Slots c s (view p m37) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 48 (by decide) (by decide) (by decide) (x))
  refine ⟨m37,(r32 (r33 (r34 (r35 (r36 (.done _)))))),⟨⟨l37.stable,fr37,saved⟩,l37.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m37,m36,m35,m34,m33,m32,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem readAgain (e : Boundary c p s)
    (h : At c p s t (c.base+152))
    (val38 : (view p t).read64 (c.frame+80) = x) :
    ∃ u, Segment c.base c.caller t (readAgainEvents c) u ∧ At c p s u (c.base+156) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x14 = some (x) := by
  let m38 := t
  have l38 : Live c p s m38 38 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p38_2 : m38.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m38,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok38 : c.access (c.frame+80) 8 := ⟨rfl,(.inl ⟨80,by decide,by decide,by decide,rfl⟩)⟩
  have value38 : loadWord p m38 (c.frame+80) = x := by
    rw [readView]
    simp only [m38,kept_view,store_view e]
    exact val38
  let m39 := advanceRegister c.base 38 m38 .x14 (x)
  obtain ⟨h38,l39⟩ := l38.load (j:=39) (ptr:=c.frame) (a:=c.frame+80) (word:=x) e
    (.Regidx 2) (.Regidx 14) 80 .x14 id rfl ok38 (e.readAligned _ _ ok38) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p38_2)) value38 put14 rfl (by decide) rfl
  have r38 : Recorded c (event c.base 38 (some (c.frame+80,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p38_2]; rfl
  have fr39 : Same c p s m39 := Same.advance h.frame c.base 38 .x14 (x)
  have mem : view p m39 = (view p t) := by
    simp only [m39,m38,kept_view,store_view e]
  have saved : Slots c s (view p m39) := by
    simp only [mem]
    exact h.saved
  refine ⟨m39,(r38 (.done _)),⟨⟨l39.stable,fr39,saved⟩,l39.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.OnDisconnect.RISCV64
