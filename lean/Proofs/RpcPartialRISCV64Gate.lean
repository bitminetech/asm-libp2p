import Models.RpcPartialRISCV64Events
import Proofs.RpcPartialRISCV64Scratch
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem getConfig (e : Boundary c p s)
    (h : At c p s t (c.base+24))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (fit6 : c.a.readWord (c.a.state+1216))
    (val4 : (view p t).read64 (c.a.state+1216) = c.a.q.enabled) :
    ∃ u, Segment c.base c.caller t (getConfigEvents c) u ∧ At c p s u (c.base+28) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x14 = some (c.a.q.enabled) := by
  let m6 := t
  have l6 : Live c p s m6 6 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p6_10 : m6.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ok6 : c.access (c.a.state+1216) 8 := ⟨rfl,(.inr fit6)⟩
  have value6 : loadWord p m6 (c.a.state+1216) = c.a.q.enabled := by
    rw [readView]
    simp only [m6,kept_view,store_view e]
    exact val4
  let m7 := advanceRegister c.base 6 m6 .x14 (c.a.q.enabled)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.a.state) (a:=c.a.state+1216) (word:=c.a.q.enabled) e
    (.Regidx 10) (.Regidx 14) 1216 .x14 id rfl ok6 (e.readAligned _ _ ok6) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p6_10)) value6 put14 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.a.state+1216,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x10).map fun a => (a+1216#64,8)) = _
    rw [p6_10]; rfl
  have fr7 : Same c p s m7 := Same.advance h.frame c.base 6 .x14 (c.a.q.enabled)
  have mem : view p m7 = (view p t) := by
    simp only [m7,m6,kept_view,store_view e]
  have saved : Slots c s (view p m7) := by
    simp only [mem]
    exact h.saved
  refine ⟨m7,(r6 (.done _)),⟨⟨l7.stable,fr7,saved⟩,l7.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]


theorem peerAddress (e : Boundary c p s)
    (h : At c p s t (c.base+32))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (fit8 : c.a.readWord (c.a.input))
    (val6 : (view p t).read64 (c.a.input) = word c.a.q.peer)
    (fit9 : c.a.readWord (c.a.state+1328))
    (val7 : (view p t).read64 (c.a.state+1328) = word c.a.q.peers) :
    ∃ u, Segment c.base c.caller t (peerAddressEvents c) u ∧ At c p s u (c.base+60) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x14 = some (((word c.a.q.peers + c.a.state) + (word c.a.q.peer * (184#64)))) ∧
      u.regs.get? .x15 = some (word c.a.q.peer) := by
  let m8 := t
  have l8 : Live c p s m8 8 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p8_11 : m8.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ok8 : c.access (c.a.input) 8 := ⟨rfl,(.inr fit8)⟩
  have value8 : loadWord p m8 (c.a.input) = word c.a.q.peer := by
    rw [readView]
    simp only [m8,kept_view,store_view e]
    exact val6
  let m9 := advanceRegister c.base 8 m8 .x15 (word c.a.q.peer)
  obtain ⟨h8,l9⟩ := l8.load (j:=9) (ptr:=c.a.input) (a:=c.a.input) (word:=word c.a.q.peer) e
    (.Regidx 11) (.Regidx 15) 0 .x15 id rfl ok8 (e.readAligned _ _ ok8) (by change c.a.input + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p8_11)) value8 put15 rfl (by decide) rfl
  have r8 : Recorded c (event c.base 8 (some (c.a.input,8))) m8 m9 := by
    apply h8.recorded
    change event c.base 8 ((m8.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p8_11]; simp
  have p9_10 : m9.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ok9 : c.access (c.a.state+1328) 8 := ⟨rfl,(.inr fit9)⟩
  have value9 : loadWord p m9 (c.a.state+1328) = word c.a.q.peers := by
    rw [readView]
    simp only [m9,m8,kept_view,store_view e]
    exact val7
  let m10 := advanceRegister c.base 9 m9 .x14 (word c.a.q.peers)
  obtain ⟨h9,l10⟩ := l9.load (j:=10) (ptr:=c.a.state) (a:=c.a.state+1328) (word:=word c.a.q.peers) e
    (.Regidx 10) (.Regidx 14) 1328 .x14 id rfl ok9 (e.readAligned _ _ ok9) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p9_10)) value9 put14 rfl (by decide) rfl
  have r9 : Recorded c (event c.base 9 (some (c.a.state+1328,8))) m9 m10 := by
    apply h9.recorded
    change event c.base 9 ((m9.regs.get? .x10).map fun a => (a+1328#64,8)) = _
    rw [p9_10]; rfl
  have p10_14 : m10.regs.get? .x14 = some (word c.a.q.peers) := by
    simp (disch := decide) only [m10,m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have p10_10 : m10.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m10,m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex10 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 10 m10) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word c.a.q.peers) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p10_14)) (reg10 _ _ ((prepare_read (by decide)).trans p10_10)) (put14 _ _)
  let m11 := advanceRegister c.base 10 m10 .x14 ((word c.a.q.peers + c.a.state))
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x14 ((word c.a.q.peers + c.a.state)) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have p11_15 : m11.regs.get? .x15 = some (word c.a.q.peer) := by
    simp (disch := decide) only [m11,m10,m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex11 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 11 m11) _ (.Regidx 15) (.Regidx 16) .ADDI (word c.a.q.peer) 0
    (reg15 _ _ ((prepare_read (by decide)).trans p11_15)) (put16 _ _)
  have same11 : BehaviourPenalty.RISCV64.immediateResult .ADDI (word c.a.q.peer) 0 = word c.a.q.peer := by
    change word c.a.q.peer + 0#64 = _
    simp
  rw [same11] at ex11
  let m12 := advanceRegister c.base 11 m11 .x16 (word c.a.q.peer)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x16 (word c.a.q.peer) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have ex12 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 12 m12) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 184
    rfl (put17 _ _)
  let m13 := advanceRegister c.base 12 m12 .x17 ((184#64))
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x17 ((184#64)) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have p13_16 : m13.regs.get? .x16 = some (word c.a.q.peer) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have p13_17 : m13.regs.get? .x17 = some ((184#64)) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex13 := ShellSize.RISCV64.execute_multiply (prepared c.base 13 m13) (.Regidx 16) (.Regidx 17) (.Regidx 16) _ _ _
    (reg16 _ _ ((prepare_read (by decide)).trans p13_16)) (reg17 _ _ ((prepare_read (by decide)).trans p13_17)) (put16 _ _)
  let m14 := advanceRegister c.base 13 m13 .x16 ((word c.a.q.peer * (184#64)))
  obtain ⟨h13,l14⟩ := l13.writeReg (j:=14) e .x16 ((word c.a.q.peer * (184#64))) rfl (by decide) rfl ex13
  have r13 : Recorded c (event c.base 13) m13 m14 := h13.recorded rfl
  have p14_14 : m14.regs.get? .x14 = some ((word c.a.q.peers + c.a.state)) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have p14_16 : m14.regs.get? .x16 = some ((word c.a.q.peer * (184#64))) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex14 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 14 m14) _ (.Regidx 14) (.Regidx 16) (.Regidx 14) .ADD ((word c.a.q.peers + c.a.state)) ((word c.a.q.peer * (184#64)))
    (reg14 _ _ ((prepare_read (by decide)).trans p14_14)) (reg16 _ _ ((prepare_read (by decide)).trans p14_16)) (put14 _ _)
  let m15 := advanceRegister c.base 14 m14 .x14 (((word c.a.q.peers + c.a.state) + (word c.a.q.peer * (184#64))))
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x14 (((word c.a.q.peers + c.a.state) + (word c.a.q.peer * (184#64)))) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have fr9 : Same c p s m9 := Same.advance h.frame c.base 8 .x15 (word c.a.q.peer)
  have fr10 : Same c p s m10 := Same.advance fr9 c.base 9 .x14 (word c.a.q.peers)
  have fr11 : Same c p s m11 := Same.advance fr10 c.base 10 .x14 ((word c.a.q.peers + c.a.state))
  have fr12 : Same c p s m12 := Same.advance fr11 c.base 11 .x16 (word c.a.q.peer)
  have fr13 : Same c p s m13 := Same.advance fr12 c.base 12 .x17 ((184#64))
  have fr14 : Same c p s m14 := Same.advance fr13 c.base 13 .x16 ((word c.a.q.peer * (184#64)))
  have fr15 : Same c p s m15 := Same.advance fr14 c.base 14 .x14 (((word c.a.q.peers + c.a.state) + (word c.a.q.peer * (184#64))))
  have mem : view p m15 = (view p t) := by
    simp only [m15,m14,m13,m12,m11,m10,m9,m8,kept_view,store_view e]
  have saved : Slots c s (view p m15) := by
    simp only [mem]
    exact h.saved
  refine ⟨m15,(r8 (r9 (r10 (r11 (r12 (r13 (r14 (.done _)))))))),⟨⟨l15.stable,fr15,saved⟩,l15.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m15,m14,m13,m12,m11,m10,m9,m8,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]


theorem peerMask (e : Boundary c p s)
    (h : At c p s t (c.base+60))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in4 : t.regs.get? .x14 = some (c.a.peer))
    (in5 : t.regs.get? .x15 = some (word c.a.q.peer))
    (fit15 : c.a.readWord (c.a.peer+72))
    (val13 : (view p t).read64 (c.a.peer+72) = c.a.q.capability) :
    ∃ u, Segment c.base c.caller t (peerMaskEvents c) u ∧ At c p s u (c.base+68) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x14 = some (c.a.peer) ∧
      u.regs.get? .x15 = some (word c.a.q.peer) ∧
      u.regs.get? .x17 = some ((c.a.q.capability &&& 64)) := by
  let m15 := t
  have l15 : Live c p s m15 15 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p15_14 : m15.regs.get? .x14 = some (c.a.peer) := by
    simp (disch := decide) only [m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok15 : c.access (c.a.peer+72) 8 := ⟨rfl,(.inr fit15)⟩
  have value15 : loadWord p m15 (c.a.peer+72) = c.a.q.capability := by
    rw [readView]
    simp only [m15,kept_view,store_view e]
    exact val13
  let m16 := advanceRegister c.base 15 m15 .x17 (c.a.q.capability)
  obtain ⟨h15,l16⟩ := l15.load (j:=16) (ptr:=c.a.peer) (a:=c.a.peer+72) (word:=c.a.q.capability) e
    (.Regidx 14) (.Regidx 17) 72 .x17 id rfl ok15 (e.readAligned _ _ ok15) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p15_14)) value15 put17 rfl (by decide) rfl
  have r15 : Recorded c (event c.base 15 (some (c.a.peer+72,8))) m15 m16 := by
    apply h15.recorded
    change event c.base 15 ((m15.regs.get? .x14).map fun a => (a+72#64,8)) = _
    rw [p15_14]; rfl
  have p16_17 : m16.regs.get? .x17 = some (c.a.q.capability) := by
    simp (disch := decide) only [m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ex16 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 16 m16) _ (.Regidx 17) (.Regidx 17) .ANDI (c.a.q.capability) 64
    (reg17 _ _ ((prepare_read (by decide)).trans p16_17)) (put17 _ _)
  let m17 := advanceRegister c.base 16 m16 .x17 ((c.a.q.capability &&& 64))
  obtain ⟨h16,l17⟩ := l16.writeReg (j:=17) e .x17 ((c.a.q.capability &&& 64)) rfl (by decide) rfl ex16
  have r16 : Recorded c (event c.base 16) m16 m17 := h16.recorded rfl
  have fr16 : Same c p s m16 := Same.advance h.frame c.base 15 .x17 (c.a.q.capability)
  have fr17 : Same c p s m17 := Same.advance fr16 c.base 16 .x17 ((c.a.q.capability &&& 64))
  have mem : view p m17 = (view p t) := by
    simp only [m17,m16,m15,kept_view,store_view e]
  have saved : Slots c s (view p m17) := by
    simp only [mem]
    exact h.saved
  refine ⟨m17,(r15 (r16 (.done _))),⟨⟨l17.stable,fr17,saved⟩,l17.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m17,m16,m15,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]


theorem rememberPeer (e : Boundary c p s)
    (h : At c p s t (c.base+72))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in4 : t.regs.get? .x14 = some (c.a.peer))
    (in5 : t.regs.get? .x15 = some (word c.a.q.peer))
    (fit18 : c.a.readWord (c.a.peer))
    (val16 : (view p t).read64 (c.a.peer) = c.a.q.generation)
    (fit22 : c.a.readWord (c.a.input+8))
    (val20 : (view p t).read64 (c.a.input+8) = word c.a.q.offset)
    (fit24 : c.a.readWord (c.a.input+16))
    (val22 : (view p t).read64 (c.a.input+16) = word c.a.q.bytes.length) :
    ∃ u, Segment c.base c.caller t (rememberPeerEvents c) u ∧ At c p s u (c.base+104) ∧
      (view p u) = ((((view p t).write64 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))).write64 (c.frame+56) (word c.a.q.offset)).write64 (c.frame+64) (word c.a.q.bytes.length)) := by
  let m18 := t
  have l18 : Live c p s m18 18 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p18_14 : m18.regs.get? .x14 = some (c.a.peer) := by
    simp (disch := decide) only [m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok18 : c.access (c.a.peer) 8 := ⟨rfl,(.inr fit18)⟩
  have value18 : loadWord p m18 (c.a.peer) = c.a.q.generation := by
    rw [readView]
    simp only [m18,kept_view,store_view e]
    exact val16
  let m19 := advanceRegister c.base 18 m18 .x16 (c.a.q.generation)
  obtain ⟨h18,l19⟩ := l18.load (j:=19) (ptr:=c.a.peer) (a:=c.a.peer) (word:=c.a.q.generation) e
    (.Regidx 14) (.Regidx 16) 0 .x16 id rfl ok18 (e.readAligned _ _ ok18) (by change c.a.peer + 0#64 = _; simp)
    (reg14 _ _ ((prepare_read (by decide)).trans p18_14)) value18 put16 rfl (by decide) rfl
  have r18 : Recorded c (event c.base 18 (some (c.a.peer,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x14).map fun a => (a+0#64,8)) = _
    rw [p18_14]; simp
  have p19_16 : m19.regs.get? .x16 = some (c.a.q.generation) := by
    simp (disch := decide) only [m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ex19 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 19 m19) _ (.Regidx 16) (.Regidx 16) .SLLI (c.a.q.generation) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p19_16)) (put16 _ _)
  let m20 := advanceRegister c.base 19 m19 .x16 ((c.a.q.generation <<< 32))
  obtain ⟨h19,l20⟩ := l19.writeReg (j:=20) e .x16 ((c.a.q.generation <<< 32)) rfl (by decide) rfl ex19
  have r19 : Recorded c (event c.base 19) m19 m20 := h19.recorded rfl
  have p20_16 : m20.regs.get? .x16 = some ((c.a.q.generation <<< 32)) := by
    simp (disch := decide) only [m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have p20_15 : m20.regs.get? .x15 = some (word c.a.q.peer) := by
    simp (disch := decide) only [m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ex20 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 20 m20) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .OR ((c.a.q.generation <<< 32)) (word c.a.q.peer)
    (reg16 _ _ ((prepare_read (by decide)).trans p20_16)) (reg15 _ _ ((prepare_read (by decide)).trans p20_15)) (put16 _ _)
  let m21 := advanceRegister c.base 20 m20 .x16 (((c.a.q.generation <<< 32) ||| word c.a.q.peer))
  obtain ⟨h20,l21⟩ := l20.writeReg (j:=21) e .x16 (((c.a.q.generation <<< 32) ||| word c.a.q.peer)) rfl (by decide) rfl ex20
  have r20 : Recorded c (event c.base 20) m20 m21 := h20.recorded rfl
  have p21_2 : m21.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have p21_16 : m21.regs.get? .x16 = some (((c.a.q.generation <<< 32) ||| word c.a.q.peer)) := by
    simp (disch := decide) only [m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok21 : c.writable (c.frame+48) := (.inl ⟨48,by decide,by decide,by decide,rfl⟩)
  let m22 := storeAdvanced p c.base 21 m21 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))
  obtain ⟨h21,l22⟩ := l21.store (j:=22) (ptr:=c.frame) (a:=c.frame+48) (word:=((c.a.q.generation <<< 32) ||| word c.a.q.peer)) e
    (.Regidx 16) (.Regidx 2) 48 rfl ok21 (e.writeAligned _ ok21) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p21_2)) (reg16 _ _ ((prepare_read (by decide)).trans p21_16)) rfl
  have r21 : Recorded c (event c.base 21 (some (c.frame+48,8))) m21 m22 := by
    apply h21.recorded
    change event c.base 21 ((m21.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p21_2]; rfl
  have p22_11 : m22.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok22 : c.access (c.a.input+8) 8 := ⟨rfl,(.inr fit22)⟩
  have value22 : loadWord p m22 (c.a.input+8) = word c.a.q.offset := by
    rw [readView]
    simp only [m22,m21,m20,m19,m18,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.input+8) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit22 hy)))]
    exact val20
  let m23 := advanceRegister c.base 22 m22 .x14 (word c.a.q.offset)
  obtain ⟨h22,l23⟩ := l22.load (j:=23) (ptr:=c.a.input) (a:=c.a.input+8) (word:=word c.a.q.offset) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok22 (e.readAligned _ _ ok22) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p22_11)) value22 put14 rfl (by decide) rfl
  have r22 : Recorded c (event c.base 22 (some (c.a.input+8,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p22_11]; rfl
  have p23_2 : m23.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have p23_14 : m23.regs.get? .x14 = some (word c.a.q.offset) := by
    simp (disch := decide) only [m23,m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok23 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,by decide,rfl⟩)
  let m24 := storeAdvanced p c.base 23 m23 (c.frame+56) (word c.a.q.offset)
  obtain ⟨h23,l24⟩ := l23.store (j:=24) (ptr:=c.frame) (a:=c.frame+56) (word:=word c.a.q.offset) e
    (.Regidx 14) (.Regidx 2) 56 rfl ok23 (e.writeAligned _ ok23) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p23_2)) (reg14 _ _ ((prepare_read (by decide)).trans p23_14)) rfl
  have r23 : Recorded c (event c.base 23 (some (c.frame+56,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p23_2]; rfl
  have p24_11 : m24.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m24,m23,m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok24 : c.access (c.a.input+16) 8 := ⟨rfl,(.inr fit24)⟩
  have value24 : loadWord p m24 (c.a.input+16) = word c.a.q.bytes.length := by
    rw [readView]
    simp only [m24,m23,m22,m21,m20,m19,m18,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+56) (fun y hx hy => e.stackApart y (e.slot _ ⟨56,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit24 hy))), Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit24 hy)))]
    exact val22
  let m25 := advanceRegister c.base 24 m24 .x15 (word c.a.q.bytes.length)
  obtain ⟨h24,l25⟩ := l24.load (j:=25) (ptr:=c.a.input) (a:=c.a.input+16) (word:=word c.a.q.bytes.length) e
    (.Regidx 11) (.Regidx 15) 16 .x15 id rfl ok24 (e.readAligned _ _ ok24) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p24_11)) value24 put15 rfl (by decide) rfl
  have r24 : Recorded c (event c.base 24 (some (c.a.input+16,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x11).map fun a => (a+16#64,8)) = _
    rw [p24_11]; rfl
  have p25_2 : m25.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have p25_15 : m25.regs.get? .x15 = some (word c.a.q.bytes.length) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok25 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m26 := storeAdvanced p c.base 25 m25 (c.frame+64) (word c.a.q.bytes.length)
  obtain ⟨h25,l26⟩ := l25.store (j:=26) (ptr:=c.frame) (a:=c.frame+64) (word:=word c.a.q.bytes.length) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok25 (e.writeAligned _ ok25) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p25_2)) (reg15 _ _ ((prepare_read (by decide)).trans p25_15)) rfl
  have r25 : Recorded c (event c.base 25 (some (c.frame+64,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p25_2]; rfl
  have fr19 : Same c p s m19 := Same.advance h.frame c.base 18 .x16 (c.a.q.generation)
  have fr20 : Same c p s m20 := Same.advance fr19 c.base 19 .x16 ((c.a.q.generation <<< 32))
  have fr21 : Same c p s m21 := Same.advance fr20 c.base 20 .x16 (((c.a.q.generation <<< 32) ||| word c.a.q.peer))
  have fr22 : Same c p s m22 := store_frame e fr21 ok21
  have fr23 : Same c p s m23 := Same.advance fr22 c.base 22 .x14 (word c.a.q.offset)
  have fr24 : Same c p s m24 := store_frame e fr23 ok23
  have fr25 : Same c p s m25 := Same.advance fr24 c.base 24 .x15 (word c.a.q.bytes.length)
  have fr26 : Same c p s m26 := store_frame e fr25 ok25
  have mem : view p m26 = ((((view p t).write64 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))).write64 (c.frame+56) (word c.a.q.offset)).write64 (c.frame+64) (word c.a.q.bytes.length)) := by
    simp only [m26,m25,m24,m23,m22,m21,m20,m19,m18,kept_view,store_view e]
  have saved : Slots c s (view p m26) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 48 (by decide) (by decide) (by decide) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))) 56 (by decide) (by decide) (by decide) (word c.a.q.offset)) 64 (by decide) (by decide) (by decide) (word c.a.q.bytes.length))
  refine ⟨m26,(r18 (r19 (r20 (r21 (r22 (r23 (r24 (r25 (.done _))))))))),⟨⟨l26.stable,fr26,saved⟩,l26.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m26,m25,m24,m23,m22,m21,m20,m19,m18,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]


end Libp2p.RpcPartial.RISCV64
