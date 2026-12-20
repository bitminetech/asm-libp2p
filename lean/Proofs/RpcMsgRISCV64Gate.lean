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

theorem peerAddress (e : Boundary c p s)
    (h : At c p s t (c.base+24))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (fit6 : c.a.readWord (c.a.input))
    (val4 : (view p t).read64 (c.a.input) = word c.a.q.peer)
    (fit7 : c.a.readWord (c.a.state+1328))
    (val5 : (view p t).read64 (c.a.state+1328) = word c.a.q.peers) :
    ∃ u, Segment c.base c.caller t (peerAddressEvents c) u ∧ At c p s u (c.base+52) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x11 = some (c.a.input) ∧
      u.regs.get? .x14 = some (((word c.a.q.peers + c.a.state) + (word c.a.q.peer * (184#64)))) ∧
      u.regs.get? .x15 = some (word c.a.q.peer) := by
  let m6 := t
  have l6 : Live c p s m6 6 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p6_11 : m6.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ok6 : c.access (c.a.input) 8 := ⟨rfl,(.inr fit6)⟩
  have value6 : loadWord p m6 (c.a.input) = word c.a.q.peer := by
    rw [readView]
    simp only [m6,kept_view,store_view e]
    exact val4
  let m7 := advanceRegister c.base 6 m6 .x15 (word c.a.q.peer)
  obtain ⟨h6,l7⟩ := l6.load (j:=7) (ptr:=c.a.input) (a:=c.a.input) (word:=word c.a.q.peer) e
    (.Regidx 11) (.Regidx 15) 0 .x15 id rfl ok6 (e.readAligned _ _ ok6) (by change c.a.input + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p6_11)) value6 put15 rfl (by decide) rfl
  have r6 : Recorded c (event c.base 6 (some (c.a.input,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p6_11]; simp
  have p7_10 : m7.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ok7 : c.access (c.a.state+1328) 8 := ⟨rfl,(.inr fit7)⟩
  have value7 : loadWord p m7 (c.a.state+1328) = word c.a.q.peers := by
    rw [readView]
    simp only [m7,m6,kept_view,store_view e]
    exact val5
  let m8 := advanceRegister c.base 7 m7 .x14 (word c.a.q.peers)
  obtain ⟨h7,l8⟩ := l7.load (j:=8) (ptr:=c.a.state) (a:=c.a.state+1328) (word:=word c.a.q.peers) e
    (.Regidx 10) (.Regidx 14) 1328 .x14 id rfl ok7 (e.readAligned _ _ ok7) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p7_10)) value7 put14 rfl (by decide) rfl
  have r7 : Recorded c (event c.base 7 (some (c.a.state+1328,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x10).map fun a => (a+1328#64,8)) = _
    rw [p7_10]; rfl
  have p8_14 : m8.regs.get? .x14 = some (word c.a.q.peers) := by
    simp (disch := decide) only [m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have p8_10 : m8.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex8 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 8 m8) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (word c.a.q.peers) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p8_14)) (reg10 _ _ ((prepare_read (by decide)).trans p8_10)) (put14 _ _)
  let m9 := advanceRegister c.base 8 m8 .x14 ((word c.a.q.peers + c.a.state))
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x14 ((word c.a.q.peers + c.a.state)) rfl (by decide) rfl ex8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have p9_15 : m9.regs.get? .x15 = some (word c.a.q.peer) := by
    simp (disch := decide) only [m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex9 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 9 m9) _ (.Regidx 15) (.Regidx 16) .ADDI (word c.a.q.peer) 0
    (reg15 _ _ ((prepare_read (by decide)).trans p9_15)) (put16 _ _)
  have same9 : BehaviourPenalty.RISCV64.immediateResult .ADDI (word c.a.q.peer) 0 = word c.a.q.peer := by
    change word c.a.q.peer + 0#64 = _
    simp
  rw [same9] at ex9
  let m10 := advanceRegister c.base 9 m9 .x16 (word c.a.q.peer)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x16 (word c.a.q.peer) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have ex10 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 10 m10) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 184
    rfl (put17 _ _)
  let m11 := advanceRegister c.base 10 m10 .x17 ((184#64))
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x17 ((184#64)) rfl (by decide) rfl ex10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have p11_16 : m11.regs.get? .x16 = some (word c.a.q.peer) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have p11_17 : m11.regs.get? .x17 = some ((184#64)) := by
    simp (disch := decide) only [m11,m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex11 := ShellSize.RISCV64.execute_multiply (prepared c.base 11 m11) (.Regidx 16) (.Regidx 17) (.Regidx 16) _ _ _
    (reg16 _ _ ((prepare_read (by decide)).trans p11_16)) (reg17 _ _ ((prepare_read (by decide)).trans p11_17)) (put16 _ _)
  let m12 := advanceRegister c.base 11 m11 .x16 ((word c.a.q.peer * (184#64)))
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x16 ((word c.a.q.peer * (184#64))) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have p12_14 : m12.regs.get? .x14 = some ((word c.a.q.peers + c.a.state)) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have p12_16 : m12.regs.get? .x16 = some ((word c.a.q.peer * (184#64))) := by
    simp (disch := decide) only [m12,m11,m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]
  have ex12 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 12 m12) _ (.Regidx 14) (.Regidx 16) (.Regidx 14) .ADD ((word c.a.q.peers + c.a.state)) ((word c.a.q.peer * (184#64)))
    (reg14 _ _ ((prepare_read (by decide)).trans p12_14)) (reg16 _ _ ((prepare_read (by decide)).trans p12_16)) (put14 _ _)
  let m13 := advanceRegister c.base 12 m12 .x14 (((word c.a.q.peers + c.a.state) + (word c.a.q.peer * (184#64))))
  obtain ⟨h12,l13⟩ := l12.writeReg (j:=13) e .x14 (((word c.a.q.peers + c.a.state) + (word c.a.q.peer * (184#64)))) rfl (by decide) rfl ex12
  have r12 : Recorded c (event c.base 12) m12 m13 := h12.recorded rfl
  have fr7 : Same c p s m7 := Same.advance h.frame c.base 6 .x15 (word c.a.q.peer)
  have fr8 : Same c p s m8 := Same.advance fr7 c.base 7 .x14 (word c.a.q.peers)
  have fr9 : Same c p s m9 := Same.advance fr8 c.base 8 .x14 ((word c.a.q.peers + c.a.state))
  have fr10 : Same c p s m10 := Same.advance fr9 c.base 9 .x16 (word c.a.q.peer)
  have fr11 : Same c p s m11 := Same.advance fr10 c.base 10 .x17 ((184#64))
  have fr12 : Same c p s m12 := Same.advance fr11 c.base 11 .x16 ((word c.a.q.peer * (184#64)))
  have fr13 : Same c p s m13 := Same.advance fr12 c.base 12 .x14 (((word c.a.q.peers + c.a.state) + (word c.a.q.peer * (184#64))))
  have mem : view p m13 = (view p t) := by
    simp only [m13,m12,m11,m10,m9,m8,m7,m6,kept_view,store_view e]
  have saved : Slots c s (view p m13) := by
    simp only [mem]
    exact h.saved
  refine ⟨m13,(r6 (r7 (r8 (r9 (r10 (r11 (r12 (.done _)))))))),⟨⟨l13.stable,fr13,saved⟩,l13.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m13,m12,m11,m10,m9,m8,m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in1]


theorem rememberPeer (e : Boundary c p s)
    (h : At c p s t (c.base+52))
    (in1 : t.regs.get? .x11 = some (c.a.input))
    (in4 : t.regs.get? .x14 = some (c.a.peer))
    (in5 : t.regs.get? .x15 = some (word c.a.q.peer))
    (fit13 : c.a.readWord (c.a.peer))
    (val11 : (view p t).read64 (c.a.peer) = c.a.q.generation)
    (fit17 : c.a.readWord (c.a.input+8))
    (val15 : (view p t).read64 (c.a.input+8) = word c.a.q.offset)
    (fit19 : c.a.readWord (c.a.input+16))
    (val17 : (view p t).read64 (c.a.input+16) = word c.a.q.bytes.length) :
    ∃ u, Segment c.base c.caller t (rememberPeerEvents c) u ∧ At c p s u (c.base+84) ∧
      (view p u) = ((((view p t).write64 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))).write64 (c.frame+56) (word c.a.q.offset)).write64 (c.frame+64) (word c.a.q.bytes.length)) := by
  let m13 := t
  have l13 : Live c p s m13 13 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p13_14 : m13.regs.get? .x14 = some (c.a.peer) := by
    simp (disch := decide) only [m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok13 : c.access (c.a.peer) 8 := ⟨rfl,(.inr fit13)⟩
  have value13 : loadWord p m13 (c.a.peer) = c.a.q.generation := by
    rw [readView]
    simp only [m13,kept_view,store_view e]
    exact val11
  let m14 := advanceRegister c.base 13 m13 .x16 (c.a.q.generation)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.a.peer) (a:=c.a.peer) (word:=c.a.q.generation) e
    (.Regidx 14) (.Regidx 16) 0 .x16 id rfl ok13 (e.readAligned _ _ ok13) (by change c.a.peer + 0#64 = _; simp)
    (reg14 _ _ ((prepare_read (by decide)).trans p13_14)) value13 put16 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.a.peer,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x14).map fun a => (a+0#64,8)) = _
    rw [p13_14]; simp
  have p14_16 : m14.regs.get? .x16 = some (c.a.q.generation) := by
    simp (disch := decide) only [m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ex14 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 14 m14) _ (.Regidx 16) (.Regidx 16) .SLLI (c.a.q.generation) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p14_16)) (put16 _ _)
  let m15 := advanceRegister c.base 14 m14 .x16 ((c.a.q.generation <<< 32))
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x16 ((c.a.q.generation <<< 32)) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  have p15_16 : m15.regs.get? .x16 = some ((c.a.q.generation <<< 32)) := by
    simp (disch := decide) only [m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have p15_15 : m15.regs.get? .x15 = some (word c.a.q.peer) := by
    simp (disch := decide) only [m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ex15 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 15 m15) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .OR ((c.a.q.generation <<< 32)) (word c.a.q.peer)
    (reg16 _ _ ((prepare_read (by decide)).trans p15_16)) (reg15 _ _ ((prepare_read (by decide)).trans p15_15)) (put16 _ _)
  let m16 := advanceRegister c.base 15 m15 .x16 (((c.a.q.generation <<< 32) ||| word c.a.q.peer))
  obtain ⟨h15,l16⟩ := l15.writeReg (j:=16) e .x16 (((c.a.q.generation <<< 32) ||| word c.a.q.peer)) rfl (by decide) rfl ex15
  have r15 : Recorded c (event c.base 15) m15 m16 := h15.recorded rfl
  have p16_2 : m16.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have p16_16 : m16.regs.get? .x16 = some (((c.a.q.generation <<< 32) ||| word c.a.q.peer)) := by
    simp (disch := decide) only [m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok16 : c.writable (c.frame+48) := (.inl ⟨48,by decide,by decide,by decide,rfl⟩)
  let m17 := storeAdvanced p c.base 16 m16 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))
  obtain ⟨h16,l17⟩ := l16.store (j:=17) (ptr:=c.frame) (a:=c.frame+48) (word:=((c.a.q.generation <<< 32) ||| word c.a.q.peer)) e
    (.Regidx 16) (.Regidx 2) 48 rfl ok16 (e.writeAligned _ ok16) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p16_2)) (reg16 _ _ ((prepare_read (by decide)).trans p16_16)) rfl
  have r16 : Recorded c (event c.base 16 (some (c.frame+48,8))) m16 m17 := by
    apply h16.recorded
    change event c.base 16 ((m16.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p16_2]; rfl
  have p17_11 : m17.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok17 : c.access (c.a.input+8) 8 := ⟨rfl,(.inr fit17)⟩
  have value17 : loadWord p m17 (c.a.input+8) = word c.a.q.offset := by
    rw [readView]
    simp only [m17,m16,m15,m14,m13,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.input+8) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit17 hy)))]
    exact val15
  let m18 := advanceRegister c.base 17 m17 .x14 (word c.a.q.offset)
  obtain ⟨h17,l18⟩ := l17.load (j:=18) (ptr:=c.a.input) (a:=c.a.input+8) (word:=word c.a.q.offset) e
    (.Regidx 11) (.Regidx 14) 8 .x14 id rfl ok17 (e.readAligned _ _ ok17) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p17_11)) value17 put14 rfl (by decide) rfl
  have r17 : Recorded c (event c.base 17 (some (c.a.input+8,8))) m17 m18 := by
    apply h17.recorded
    change event c.base 17 ((m17.regs.get? .x11).map fun a => (a+8#64,8)) = _
    rw [p17_11]; rfl
  have p18_2 : m18.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have p18_14 : m18.regs.get? .x14 = some (word c.a.q.offset) := by
    simp (disch := decide) only [m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok18 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,by decide,rfl⟩)
  let m19 := storeAdvanced p c.base 18 m18 (c.frame+56) (word c.a.q.offset)
  obtain ⟨h18,l19⟩ := l18.store (j:=19) (ptr:=c.frame) (a:=c.frame+56) (word:=word c.a.q.offset) e
    (.Regidx 14) (.Regidx 2) 56 rfl ok18 (e.writeAligned _ ok18) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p18_2)) (reg14 _ _ ((prepare_read (by decide)).trans p18_14)) rfl
  have r18 : Recorded c (event c.base 18 (some (c.frame+56,8))) m18 m19 := by
    apply h18.recorded
    change event c.base 18 ((m18.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p18_2]; rfl
  have p19_11 : m19.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok19 : c.access (c.a.input+16) 8 := ⟨rfl,(.inr fit19)⟩
  have value19 : loadWord p m19 (c.a.input+16) = word c.a.q.bytes.length := by
    rw [readView]
    simp only [m19,m18,m17,m16,m15,m14,m13,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+56) (fun y hx hy => e.stackApart y (e.slot _ ⟨56,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit19 hy))), Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit19 hy)))]
    exact val17
  let m20 := advanceRegister c.base 19 m19 .x15 (word c.a.q.bytes.length)
  obtain ⟨h19,l20⟩ := l19.load (j:=20) (ptr:=c.a.input) (a:=c.a.input+16) (word:=word c.a.q.bytes.length) e
    (.Regidx 11) (.Regidx 15) 16 .x15 id rfl ok19 (e.readAligned _ _ ok19) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans p19_11)) value19 put15 rfl (by decide) rfl
  have r19 : Recorded c (event c.base 19 (some (c.a.input+16,8))) m19 m20 := by
    apply h19.recorded
    change event c.base 19 ((m19.regs.get? .x11).map fun a => (a+16#64,8)) = _
    rw [p19_11]; rfl
  have p20_2 : m20.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have p20_15 : m20.regs.get? .x15 = some (word c.a.q.bytes.length) := by
    simp (disch := decide) only [m20,m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]
  have ok20 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m21 := storeAdvanced p c.base 20 m20 (c.frame+64) (word c.a.q.bytes.length)
  obtain ⟨h20,l21⟩ := l20.store (j:=21) (ptr:=c.frame) (a:=c.frame+64) (word:=word c.a.q.bytes.length) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok20 (e.writeAligned _ ok20) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p20_2)) (reg15 _ _ ((prepare_read (by decide)).trans p20_15)) rfl
  have r20 : Recorded c (event c.base 20 (some (c.frame+64,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p20_2]; rfl
  have fr14 : Same c p s m14 := Same.advance h.frame c.base 13 .x16 (c.a.q.generation)
  have fr15 : Same c p s m15 := Same.advance fr14 c.base 14 .x16 ((c.a.q.generation <<< 32))
  have fr16 : Same c p s m16 := Same.advance fr15 c.base 15 .x16 (((c.a.q.generation <<< 32) ||| word c.a.q.peer))
  have fr17 : Same c p s m17 := store_frame e fr16 ok16
  have fr18 : Same c p s m18 := Same.advance fr17 c.base 17 .x14 (word c.a.q.offset)
  have fr19 : Same c p s m19 := store_frame e fr18 ok18
  have fr20 : Same c p s m20 := Same.advance fr19 c.base 19 .x15 (word c.a.q.bytes.length)
  have fr21 : Same c p s m21 := store_frame e fr20 ok20
  have mem : view p m21 = ((((view p t).write64 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))).write64 (c.frame+56) (word c.a.q.offset)).write64 (c.frame+64) (word c.a.q.bytes.length)) := by
    simp only [m21,m20,m19,m18,m17,m16,m15,m14,m13,kept_view,store_view e]
  have saved : Slots c s (view p m21) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 48 (by decide) (by decide) (by decide) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))) 56 (by decide) (by decide) (by decide) (word c.a.q.offset)) 64 (by decide) (by decide) (by decide) (word c.a.q.bytes.length))
  refine ⟨m21,(r13 (r14 (r15 (r16 (r17 (r18 (r19 (r20 (.done _))))))))),⟨⟨l21.stable,fr21,saved⟩,l21.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m21,m20,m19,m18,m17,m16,m15,m14,m13,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in1,in4,in5]


theorem emptyFields (e : Boundary c p s)
    (h : At c p s t (c.base+84)) :
    ∃ u, Segment c.base c.caller t (emptyFieldsEvents c) u ∧ At c p s u (c.base+108) ∧
      (view p u) = ((((((view p t).write64 (c.frame+72) ((0#64))).write64 (c.frame+80) ((0#64))).write64 (c.frame+88) ((0#64))).write64 (c.frame+120) ((0#64))).write64 (c.frame+128) ((0#64))) := by
  let m21 := t
  have l21 : Live c p s m21 21 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex21 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 21 m21) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same21 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same21] at ex21
  let m22 := advanceRegister c.base 21 m21 .x16 ((0#64))
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x16 ((0#64)) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have p22_2 : m22.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p22_16 : m22.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok22 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m23 := storeAdvanced p c.base 22 m22 (c.frame+72) ((0#64))
  obtain ⟨h22,l23⟩ := l22.store (j:=23) (ptr:=c.frame) (a:=c.frame+72) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 72 rfl ok22 (e.writeAligned _ ok22) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p22_2)) (reg16 _ _ ((prepare_read (by decide)).trans p22_16)) rfl
  have r22 : Recorded c (event c.base 22 (some (c.frame+72,8))) m22 m23 := by
    apply h22.recorded
    change event c.base 22 ((m22.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p22_2]; rfl
  have p23_2 : m23.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p23_16 : m23.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok23 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,by decide,rfl⟩)
  let m24 := storeAdvanced p c.base 23 m23 (c.frame+80) ((0#64))
  obtain ⟨h23,l24⟩ := l23.store (j:=24) (ptr:=c.frame) (a:=c.frame+80) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 80 rfl ok23 (e.writeAligned _ ok23) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p23_2)) (reg16 _ _ ((prepare_read (by decide)).trans p23_16)) rfl
  have r23 : Recorded c (event c.base 23 (some (c.frame+80,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p23_2]; rfl
  have p24_2 : m24.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m24,m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p24_16 : m24.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m24,m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok24 : c.writable (c.frame+88) := (.inl ⟨88,by decide,by decide,by decide,rfl⟩)
  let m25 := storeAdvanced p c.base 24 m24 (c.frame+88) ((0#64))
  obtain ⟨h24,l25⟩ := l24.store (j:=25) (ptr:=c.frame) (a:=c.frame+88) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 88 rfl ok24 (e.writeAligned _ ok24) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p24_2)) (reg16 _ _ ((prepare_read (by decide)).trans p24_16)) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+88,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p24_2]; rfl
  have p25_2 : m25.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p25_16 : m25.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m25,m24,m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok25 : c.writable (c.frame+120) := (.inl ⟨120,by decide,by decide,by decide,rfl⟩)
  let m26 := storeAdvanced p c.base 25 m25 (c.frame+120) ((0#64))
  obtain ⟨h25,l26⟩ := l25.store (j:=26) (ptr:=c.frame) (a:=c.frame+120) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 120 rfl ok25 (e.writeAligned _ ok25) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p25_2)) (reg16 _ _ ((prepare_read (by decide)).trans p25_16)) rfl
  have r25 : Recorded c (event c.base 25 (some (c.frame+120,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x2).map fun a => (a+120#64,8)) = _
    rw [p25_2]; rfl
  have p26_2 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have p26_16 : m26.regs.get? .x16 = some ((0#64)) := by
    simp (disch := decide) only [m26,m25,m24,m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok26 : c.writable (c.frame+128) := (.inl ⟨128,by decide,by decide,by decide,rfl⟩)
  let m27 := storeAdvanced p c.base 26 m26 (c.frame+128) ((0#64))
  obtain ⟨h26,l27⟩ := l26.store (j:=27) (ptr:=c.frame) (a:=c.frame+128) (word:=(0#64)) e
    (.Regidx 16) (.Regidx 2) 128 rfl ok26 (e.writeAligned _ ok26) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p26_2)) (reg16 _ _ ((prepare_read (by decide)).trans p26_16)) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+128,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p26_2]; rfl
  have fr22 : Same c p s m22 := Same.advance h.frame c.base 21 .x16 ((0#64))
  have fr23 : Same c p s m23 := store_frame e fr22 ok22
  have fr24 : Same c p s m24 := store_frame e fr23 ok23
  have fr25 : Same c p s m25 := store_frame e fr24 ok24
  have fr26 : Same c p s m26 := store_frame e fr25 ok25
  have fr27 : Same c p s m27 := store_frame e fr26 ok26
  have mem : view p m27 = ((((((view p t).write64 (c.frame+72) ((0#64))).write64 (c.frame+80) ((0#64))).write64 (c.frame+88) ((0#64))).write64 (c.frame+120) ((0#64))).write64 (c.frame+128) ((0#64))) := by
    simp only [m27,m26,m25,m24,m23,m22,m21,kept_view,store_view e]
  have saved : Slots c s (view p m27) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) ((0#64))) 80 (by decide) (by decide) (by decide) ((0#64))) 88 (by decide) (by decide) (by decide) ((0#64))) 120 (by decide) (by decide) (by decide) ((0#64))) 128 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨m27,(r21 (r22 (r23 (r24 (r25 (r26 (.done _))))))),⟨⟨l27.stable,fr27,saved⟩,l27.pc,?_⟩,mem⟩
  all_goals simp (disch := decide) only [m27,m26,m25,m24,m23,m22,m21,advance_known,advance_other,store_other,redirected,proceeded,h.stack]


end Libp2p.RpcMsg.RISCV64
