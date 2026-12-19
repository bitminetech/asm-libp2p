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
theorem allocations (e : Boundary c p s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c p s t (c.base+92))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.stream r))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (word r.free.streams))
    (val21 : (view p t).read64 (c.a.stream r+312) = r.free.rpc.offset)
    (val23 : (view p t).read64 (c.a.stream r+288) = r.free.proposals.offset) :
    ∃ u, Segment c.base c.caller t (allocationsEvents c r) u ∧ At c p s u (c.base+108) ∧
      (view p u) = (((view p t).write64 (c.frame+72) (r.free.rpc.offset)).write64 (c.frame+80) (r.free.proposals.offset)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.stream r) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (word r.free.streams) := by
  let m23 := t
  have l23 : Live c p s m23 23 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p23_13 : m23.regs.get? .x13 = some (c.a.stream r) := by
    simp (disch := decide) only [m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok23 : c.access (c.a.stream r+312) 8 := ⟨rfl,(.inr (.streamField r member 312 (by decide) (by decide)))⟩
  have value23 : loadWord p m23 (c.a.stream r+312) = r.free.rpc.offset := by
    rw [readView]
    simp only [m23,kept_view,store_view e]
    exact val21
  let m24 := advanceRegister c.base 23 m23 .x16 (r.free.rpc.offset)
  obtain ⟨h23,l24⟩ := l23.load (j:=24) (ptr:=c.a.stream r) (a:=c.a.stream r+312) (word:=r.free.rpc.offset) e
    (.Regidx 13) (.Regidx 16) 312 .x16 id rfl ok23 (e.readAligned _ _ ok23) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p23_13)) value23 put16 rfl (by decide) rfl
  have r23 : Recorded c (event c.base 23 (some (c.a.stream r+312,8))) m23 m24 := by
    apply h23.recorded
    change event c.base 23 ((m23.regs.get? .x13).map fun a => (a+312#64,8)) = _
    rw [p23_13]; rfl
  have p24_2 : m24.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p24_16 : m24.regs.get? .x16 = some (r.free.rpc.offset) := by
    simp (disch := decide) only [m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok24 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m25 := storeAdvanced p c.base 24 m24 (c.frame+72) (r.free.rpc.offset)
  obtain ⟨h24,l25⟩ := l24.store (j:=25) (ptr:=c.frame) (a:=c.frame+72) (word:=r.free.rpc.offset) e
    (.Regidx 16) (.Regidx 2) 72 rfl ok24 (e.writeAligned _ ok24) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p24_2)) (reg16 _ _ ((prepare_read (by decide)).trans p24_16)) rfl
  have r24 : Recorded c (event c.base 24 (some (c.frame+72,8))) m24 m25 := by
    apply h24.recorded
    change event c.base 24 ((m24.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p24_2]; rfl
  have p25_13 : m25.regs.get? .x13 = some (c.a.stream r) := by
    simp (disch := decide) only [m25,m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok25 : c.access (c.a.stream r+288) 8 := ⟨rfl,(.inr (.streamField r member 288 (by decide) (by decide)))⟩
  have value25 : loadWord p m25 (c.a.stream r+288) = r.free.proposals.offset := by
    rw [readView]
    simp only [m25,m24,m23,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.stream r+288) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 288 (by decide) (by decide)) hy)))]
    exact val23
  let m26 := advanceRegister c.base 25 m25 .x16 (r.free.proposals.offset)
  obtain ⟨h25,l26⟩ := l25.load (j:=26) (ptr:=c.a.stream r) (a:=c.a.stream r+288) (word:=r.free.proposals.offset) e
    (.Regidx 13) (.Regidx 16) 288 .x16 id rfl ok25 (e.readAligned _ _ ok25) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p25_13)) value25 put16 rfl (by decide) rfl
  have r25 : Recorded c (event c.base 25 (some (c.a.stream r+288,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x13).map fun a => (a+288#64,8)) = _
    rw [p25_13]; rfl
  have p26_2 : m26.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m26,m25,m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p26_16 : m26.regs.get? .x16 = some (r.free.proposals.offset) := by
    simp (disch := decide) only [m26,m25,m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok26 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,by decide,rfl⟩)
  let m27 := storeAdvanced p c.base 26 m26 (c.frame+80) (r.free.proposals.offset)
  obtain ⟨h26,l27⟩ := l26.store (j:=27) (ptr:=c.frame) (a:=c.frame+80) (word:=r.free.proposals.offset) e
    (.Regidx 16) (.Regidx 2) 80 rfl ok26 (e.writeAligned _ ok26) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p26_2)) (reg16 _ _ ((prepare_read (by decide)).trans p26_16)) rfl
  have r26 : Recorded c (event c.base 26 (some (c.frame+80,8))) m26 m27 := by
    apply h26.recorded
    change event c.base 26 ((m26.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p26_2]; rfl
  have fr24 : Same c p s m24 := Same.advance h.frame c.base 23 .x16 (r.free.rpc.offset)
  have fr25 : Same c p s m25 := store_frame e fr24 ok24
  have fr26 : Same c p s m26 := Same.advance fr25 c.base 25 .x16 (r.free.proposals.offset)
  have fr27 : Same c p s m27 := store_frame e fr26 ok26
  have mem : view p m27 = (((view p t).write64 (c.frame+72) (r.free.rpc.offset)).write64 (c.frame+80) (r.free.proposals.offset)) := by
    simp only [m27,m26,m25,m24,m23,kept_view,store_view e]
  have saved : Slots c s (view p m27) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (r.free.rpc.offset)) 80 (by decide) (by decide) (by decide) (r.free.proposals.offset))
  refine ⟨m27,(r23 (r24 (r25 (r26 (.done _))))),⟨⟨l27.stable,fr27,saved⟩,l27.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m27,m26,m25,m24,m23,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]

theorem owner (e : Boundary c p s) {r : StreamKill.Request}
    (h : At c p s t (c.base+108))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.stream r))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (word r.free.streams)) :
    ∃ u, Segment c.base c.caller t (ownerEvents c) u ∧ At c p s u (c.base+124) ∧
      (view p u) = (((view p t).write64 (c.frame+96) (word (conn c.a.q))).write64 (c.frame+104) ((word (conn c.a.q) + 1520))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.stream r) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (word r.free.streams) := by
  let m27 := t
  have l27 : Live c p s m27 27 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p27_2 : m27.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok27 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value27 : loadWord p m27 (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    simp only [m27,kept_view,store_view e]
    exact h.saved.offset
  let m28 := advanceRegister c.base 27 m27 .x16 (word (conn c.a.q))
  obtain ⟨h27,l28⟩ := l27.load (j:=28) (ptr:=c.frame) (a:=c.frame+48) (word:=word (conn c.a.q)) e
    (.Regidx 2) (.Regidx 16) 48 .x16 id rfl ok27 (e.readAligned _ _ ok27) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p27_2)) value27 put16 rfl (by decide) rfl
  have r27 : Recorded c (event c.base 27 (some (c.frame+48,8))) m27 m28 := by
    apply h27.recorded
    change event c.base 27 ((m27.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p27_2]; rfl
  have p28_2 : m28.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p28_16 : m28.regs.get? .x16 = some (word (conn c.a.q)) := by
    simp (disch := decide) only [m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok28 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,by decide,rfl⟩)
  let m29 := storeAdvanced p c.base 28 m28 (c.frame+96) (word (conn c.a.q))
  obtain ⟨h28,l29⟩ := l28.store (j:=29) (ptr:=c.frame) (a:=c.frame+96) (word:=word (conn c.a.q)) e
    (.Regidx 16) (.Regidx 2) 96 rfl ok28 (e.writeAligned _ ok28) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p28_2)) (reg16 _ _ ((prepare_read (by decide)).trans p28_16)) rfl
  have r28 : Recorded c (event c.base 28 (some (c.frame+96,8))) m28 m29 := by
    apply h28.recorded
    change event c.base 28 ((m28.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p28_2]; rfl
  have p29_16 : m29.regs.get? .x16 = some (word (conn c.a.q)) := by
    simp (disch := decide) only [m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ex29 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 29 m29) _ (.Regidx 16) (.Regidx 16) .ADDI (word (conn c.a.q)) 1520
    (reg16 _ _ ((prepare_read (by decide)).trans p29_16)) (put16 _ _)
  let m30 := advanceRegister c.base 29 m29 .x16 ((word (conn c.a.q) + 1520))
  obtain ⟨h29,l30⟩ := l29.writeReg (j:=30) e .x16 ((word (conn c.a.q) + 1520)) rfl (by decide) rfl ex29
  have r29 : Recorded c (event c.base 29) m29 m30 := h29.recorded rfl
  have p30_2 : m30.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m30,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p30_16 : m30.regs.get? .x16 = some ((word (conn c.a.q) + 1520)) := by
    simp (disch := decide) only [m30,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok30 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,by decide,rfl⟩)
  let m31 := storeAdvanced p c.base 30 m30 (c.frame+104) ((word (conn c.a.q) + 1520))
  obtain ⟨h30,l31⟩ := l30.store (j:=31) (ptr:=c.frame) (a:=c.frame+104) (word:=(word (conn c.a.q) + 1520)) e
    (.Regidx 16) (.Regidx 2) 104 rfl ok30 (e.writeAligned _ ok30) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p30_2)) (reg16 _ _ ((prepare_read (by decide)).trans p30_16)) rfl
  have r30 : Recorded c (event c.base 30 (some (c.frame+104,8))) m30 m31 := by
    apply h30.recorded
    change event c.base 30 ((m30.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p30_2]; rfl
  have fr28 : Same c p s m28 := Same.advance h.frame c.base 27 .x16 (word (conn c.a.q))
  have fr29 : Same c p s m29 := store_frame e fr28 ok28
  have fr30 : Same c p s m30 := Same.advance fr29 c.base 29 .x16 ((word (conn c.a.q) + 1520))
  have fr31 : Same c p s m31 := store_frame e fr30 ok30
  have mem : view p m31 = (((view p t).write64 (c.frame+96) (word (conn c.a.q))).write64 (c.frame+104) ((word (conn c.a.q) + 1520))) := by
    simp only [m31,m30,m29,m28,m27,kept_view,store_view e]
  have saved : Slots c s (view p m31) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (word (conn c.a.q))) 104 (by decide) (by decide) (by decide) ((word (conn c.a.q) + 1520)))
  refine ⟨m31,(r27 (r28 (r29 (r30 (.done _))))),⟨⟨l31.stable,fr31,saved⟩,l31.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m31,m30,m29,m28,m27,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]

theorem counts (e : Boundary c p s) {r : StreamKill.Request}
    (h : At c p s t (c.base+124))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.stream r))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (word r.free.streams))
    (val29 : (view p t).read64 (c.a.connection+1528) = r.free.live)
    (val31 : (view p t).read64 (c.a.connection+1544) = r.free.cursor) :
    ∃ u, Segment c.base c.caller t (countsEvents c) u ∧ At c p s u (c.base+140) ∧
      (view p u) = (((view p t).write64 (c.frame+176) (r.free.live)).write64 (c.frame+184) (r.free.cursor)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.stream r) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (word r.free.streams) := by
  let m31 := t
  have l31 : Live c p s m31 31 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p31_14 : m31.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m31,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok31 : c.access (c.a.connection+1528) 8 := ⟨rfl,(.inr (.connField 1528 (by decide) (by decide)))⟩
  have value31 : loadWord p m31 (c.a.connection+1528) = r.free.live := by
    rw [readView]
    simp only [m31,kept_view,store_view e]
    exact val29
  let m32 := advanceRegister c.base 31 m31 .x16 (r.free.live)
  obtain ⟨h31,l32⟩ := l31.load (j:=32) (ptr:=c.a.connection) (a:=c.a.connection+1528) (word:=r.free.live) e
    (.Regidx 14) (.Regidx 16) 1528 .x16 id rfl ok31 (e.readAligned _ _ ok31) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p31_14)) value31 put16 rfl (by decide) rfl
  have r31 : Recorded c (event c.base 31 (some (c.a.connection+1528,8))) m31 m32 := by
    apply h31.recorded
    change event c.base 31 ((m31.regs.get? .x14).map fun a => (a+1528#64,8)) = _
    rw [p31_14]; rfl
  have p32_2 : m32.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m32,m31,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p32_16 : m32.regs.get? .x16 = some (r.free.live) := by
    simp (disch := decide) only [m32,m31,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok32 : c.writable (c.frame+176) := (.inl ⟨176,by decide,by decide,by decide,rfl⟩)
  let m33 := storeAdvanced p c.base 32 m32 (c.frame+176) (r.free.live)
  obtain ⟨h32,l33⟩ := l32.store (j:=33) (ptr:=c.frame) (a:=c.frame+176) (word:=r.free.live) e
    (.Regidx 16) (.Regidx 2) 176 rfl ok32 (e.writeAligned _ ok32) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p32_2)) (reg16 _ _ ((prepare_read (by decide)).trans p32_16)) rfl
  have r32 : Recorded c (event c.base 32 (some (c.frame+176,8))) m32 m33 := by
    apply h32.recorded
    change event c.base 32 ((m32.regs.get? .x2).map fun a => (a+176#64,8)) = _
    rw [p32_2]; rfl
  have p33_14 : m33.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m33,m32,m31,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok33 : c.access (c.a.connection+1544) 8 := ⟨rfl,(.inr (.connField 1544 (by decide) (by decide)))⟩
  have value33 : loadWord p m33 (c.a.connection+1544) = r.free.cursor := by
    rw [readView]
    simp only [m33,m32,m31,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+176) (fun y hx hy => e.stackApart y (e.slot _ ⟨176,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.connField 1544 (by decide) (by decide)) hy)))]
    exact val31
  let m34 := advanceRegister c.base 33 m33 .x16 (r.free.cursor)
  obtain ⟨h33,l34⟩ := l33.load (j:=34) (ptr:=c.a.connection) (a:=c.a.connection+1544) (word:=r.free.cursor) e
    (.Regidx 14) (.Regidx 16) 1544 .x16 id rfl ok33 (e.readAligned _ _ ok33) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p33_14)) value33 put16 rfl (by decide) rfl
  have r33 : Recorded c (event c.base 33 (some (c.a.connection+1544,8))) m33 m34 := by
    apply h33.recorded
    change event c.base 33 ((m33.regs.get? .x14).map fun a => (a+1544#64,8)) = _
    rw [p33_14]; rfl
  have p34_2 : m34.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m34,m33,m32,m31,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p34_16 : m34.regs.get? .x16 = some (r.free.cursor) := by
    simp (disch := decide) only [m34,m33,m32,m31,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok34 : c.writable (c.frame+184) := (.inl ⟨184,by decide,by decide,by decide,rfl⟩)
  let m35 := storeAdvanced p c.base 34 m34 (c.frame+184) (r.free.cursor)
  obtain ⟨h34,l35⟩ := l34.store (j:=35) (ptr:=c.frame) (a:=c.frame+184) (word:=r.free.cursor) e
    (.Regidx 16) (.Regidx 2) 184 rfl ok34 (e.writeAligned _ ok34) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p34_2)) (reg16 _ _ ((prepare_read (by decide)).trans p34_16)) rfl
  have r34 : Recorded c (event c.base 34 (some (c.frame+184,8))) m34 m35 := by
    apply h34.recorded
    change event c.base 34 ((m34.regs.get? .x2).map fun a => (a+184#64,8)) = _
    rw [p34_2]; rfl
  have fr32 : Same c p s m32 := Same.advance h.frame c.base 31 .x16 (r.free.live)
  have fr33 : Same c p s m33 := store_frame e fr32 ok32
  have fr34 : Same c p s m34 := Same.advance fr33 c.base 33 .x16 (r.free.cursor)
  have fr35 : Same c p s m35 := store_frame e fr34 ok34
  have mem : view p m35 = (((view p t).write64 (c.frame+176) (r.free.live)).write64 (c.frame+184) (r.free.cursor)) := by
    simp only [m35,m34,m33,m32,m31,kept_view,store_view e]
  have saved : Slots c s (view p m35) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 176 (by decide) (by decide) (by decide) (r.free.live)) 184 (by decide) (by decide) (by decide) (r.free.cursor))
  refine ⟨m35,(r31 (r32 (r33 (r34 (.done _))))),⟨⟨l35.stable,fr35,saved⟩,l35.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m35,m34,m33,m32,m31,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]

theorem metadata (e : Boundary c p s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c p s t (c.base+140))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.stream r))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (word r.free.streams))
    (val33 : (view p t).read64 (c.a.connection+1464) = r.free.current)
    (val35 : (view p t).read64 (c.a.stream r+24) = r.reset.flags) :
    ∃ u, Segment c.base c.caller t (metadataEvents c r) u ∧ At c p s u (c.base+156) ∧
      (view p u) = (((view p t).write64 (c.frame+192) (r.free.current)).write64 (c.frame+128) (r.reset.flags)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.stream r) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (word r.free.streams) := by
  let m35 := t
  have l35 : Live c p s m35 35 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p35_14 : m35.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m35,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok35 : c.access (c.a.connection+1464) 8 := ⟨rfl,(.inr (.connField 1464 (by decide) (by decide)))⟩
  have value35 : loadWord p m35 (c.a.connection+1464) = r.free.current := by
    rw [readView]
    simp only [m35,kept_view,store_view e]
    exact val33
  let m36 := advanceRegister c.base 35 m35 .x16 (r.free.current)
  obtain ⟨h35,l36⟩ := l35.load (j:=36) (ptr:=c.a.connection) (a:=c.a.connection+1464) (word:=r.free.current) e
    (.Regidx 14) (.Regidx 16) 1464 .x16 id rfl ok35 (e.readAligned _ _ ok35) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p35_14)) value35 put16 rfl (by decide) rfl
  have r35 : Recorded c (event c.base 35 (some (c.a.connection+1464,8))) m35 m36 := by
    apply h35.recorded
    change event c.base 35 ((m35.regs.get? .x14).map fun a => (a+1464#64,8)) = _
    rw [p35_14]; rfl
  have p36_2 : m36.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m36,m35,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p36_16 : m36.regs.get? .x16 = some (r.free.current) := by
    simp (disch := decide) only [m36,m35,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok36 : c.writable (c.frame+192) := (.inl ⟨192,by decide,by decide,by decide,rfl⟩)
  let m37 := storeAdvanced p c.base 36 m36 (c.frame+192) (r.free.current)
  obtain ⟨h36,l37⟩ := l36.store (j:=37) (ptr:=c.frame) (a:=c.frame+192) (word:=r.free.current) e
    (.Regidx 16) (.Regidx 2) 192 rfl ok36 (e.writeAligned _ ok36) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p36_2)) (reg16 _ _ ((prepare_read (by decide)).trans p36_16)) rfl
  have r36 : Recorded c (event c.base 36 (some (c.frame+192,8))) m36 m37 := by
    apply h36.recorded
    change event c.base 36 ((m36.regs.get? .x2).map fun a => (a+192#64,8)) = _
    rw [p36_2]; rfl
  have p37_13 : m37.regs.get? .x13 = some (c.a.stream r) := by
    simp (disch := decide) only [m37,m36,m35,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok37 : c.access (c.a.stream r+24) 8 := ⟨rfl,(.inr (.streamField r member 24 (by decide) (by decide)))⟩
  have value37 : loadWord p m37 (c.a.stream r+24) = r.reset.flags := by
    rw [readView]
    simp only [m37,m36,m35,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.stream r+24) (keepStore _ _ (p:=c.frame+192) (fun y hx hy => e.stackApart y (e.slot _ ⟨192,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 24 (by decide) (by decide)) hy)))]
    exact val35
  let m38 := advanceRegister c.base 37 m37 .x16 (r.reset.flags)
  obtain ⟨h37,l38⟩ := l37.load (j:=38) (ptr:=c.a.stream r) (a:=c.a.stream r+24) (word:=r.reset.flags) e
    (.Regidx 13) (.Regidx 16) 24 .x16 id rfl ok37 (e.readAligned _ _ ok37) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p37_13)) value37 put16 rfl (by decide) rfl
  have r37 : Recorded c (event c.base 37 (some (c.a.stream r+24,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x13).map fun a => (a+24#64,8)) = _
    rw [p37_13]; rfl
  have p38_2 : m38.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m38,m37,m36,m35,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p38_16 : m38.regs.get? .x16 = some (r.reset.flags) := by
    simp (disch := decide) only [m38,m37,m36,m35,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok38 : c.writable (c.frame+128) := (.inl ⟨128,by decide,by decide,by decide,rfl⟩)
  let m39 := storeAdvanced p c.base 38 m38 (c.frame+128) (r.reset.flags)
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (ptr:=c.frame) (a:=c.frame+128) (word:=r.reset.flags) e
    (.Regidx 16) (.Regidx 2) 128 rfl ok38 (e.writeAligned _ ok38) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p38_2)) (reg16 _ _ ((prepare_read (by decide)).trans p38_16)) rfl
  have r38 : Recorded c (event c.base 38 (some (c.frame+128,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x2).map fun a => (a+128#64,8)) = _
    rw [p38_2]; rfl
  have fr36 : Same c p s m36 := Same.advance h.frame c.base 35 .x16 (r.free.current)
  have fr37 : Same c p s m37 := store_frame e fr36 ok36
  have fr38 : Same c p s m38 := Same.advance fr37 c.base 37 .x16 (r.reset.flags)
  have fr39 : Same c p s m39 := store_frame e fr38 ok38
  have mem : view p m39 = (((view p t).write64 (c.frame+192) (r.free.current)).write64 (c.frame+128) (r.reset.flags)) := by
    simp only [m39,m38,m37,m36,m35,kept_view,store_view e]
  have saved : Slots c s (view p m39) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 192 (by decide) (by decide) (by decide) (r.free.current)) 128 (by decide) (by decide) (by decide) (r.reset.flags))
  refine ⟨m39,(r35 (r36 (r37 (r38 (.done _))))),⟨⟨l39.stable,fr39,saved⟩,l39.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m39,m38,m37,m36,m35,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]

theorem queue (e : Boundary c p s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c p s t (c.base+156))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.stream r))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (word r.free.streams))
    (val37 : (view p t).read64 (c.a.stream r+96) = r.free.tail)
    (val39 : (view p t).read64 (c.a.stream r+104) = r.free.bytes) :
    ∃ u, Segment c.base c.caller t (queueEvents c r) u ∧ At c p s u (c.base+172) ∧
      (view p u) = (((view p t).write64 (c.frame+136) (r.free.tail)).write64 (c.frame+144) (r.free.bytes)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.stream r) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (word r.free.streams) := by
  let m39 := t
  have l39 : Live c p s m39 39 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p39_13 : m39.regs.get? .x13 = some (c.a.stream r) := by
    simp (disch := decide) only [m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok39 : c.access (c.a.stream r+96) 8 := ⟨rfl,(.inr (.streamField r member 96 (by decide) (by decide)))⟩
  have value39 : loadWord p m39 (c.a.stream r+96) = r.free.tail := by
    rw [readView]
    simp only [m39,kept_view,store_view e]
    exact val37
  let m40 := advanceRegister c.base 39 m39 .x16 (r.free.tail)
  obtain ⟨h39,l40⟩ := l39.load (j:=40) (ptr:=c.a.stream r) (a:=c.a.stream r+96) (word:=r.free.tail) e
    (.Regidx 13) (.Regidx 16) 96 .x16 id rfl ok39 (e.readAligned _ _ ok39) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p39_13)) value39 put16 rfl (by decide) rfl
  have r39 : Recorded c (event c.base 39 (some (c.a.stream r+96,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x13).map fun a => (a+96#64,8)) = _
    rw [p39_13]; rfl
  have p40_2 : m40.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p40_16 : m40.regs.get? .x16 = some (r.free.tail) := by
    simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok40 : c.writable (c.frame+136) := (.inl ⟨136,by decide,by decide,by decide,rfl⟩)
  let m41 := storeAdvanced p c.base 40 m40 (c.frame+136) (r.free.tail)
  obtain ⟨h40,l41⟩ := l40.store (j:=41) (ptr:=c.frame) (a:=c.frame+136) (word:=r.free.tail) e
    (.Regidx 16) (.Regidx 2) 136 rfl ok40 (e.writeAligned _ ok40) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p40_2)) (reg16 _ _ ((prepare_read (by decide)).trans p40_16)) rfl
  have r40 : Recorded c (event c.base 40 (some (c.frame+136,8))) m40 m41 := by
    apply h40.recorded
    change event c.base 40 ((m40.regs.get? .x2).map fun a => (a+136#64,8)) = _
    rw [p40_2]; rfl
  have p41_13 : m41.regs.get? .x13 = some (c.a.stream r) := by
    simp (disch := decide) only [m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok41 : c.access (c.a.stream r+104) 8 := ⟨rfl,(.inr (.streamField r member 104 (by decide) (by decide)))⟩
  have value41 : loadWord p m41 (c.a.stream r+104) = r.free.bytes := by
    rw [readView]
    simp only [m41,m40,m39,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.stream r+104) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 104 (by decide) (by decide)) hy)))]
    exact val39
  let m42 := advanceRegister c.base 41 m41 .x16 (r.free.bytes)
  obtain ⟨h41,l42⟩ := l41.load (j:=42) (ptr:=c.a.stream r) (a:=c.a.stream r+104) (word:=r.free.bytes) e
    (.Regidx 13) (.Regidx 16) 104 .x16 id rfl ok41 (e.readAligned _ _ ok41) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p41_13)) value41 put16 rfl (by decide) rfl
  have r41 : Recorded c (event c.base 41 (some (c.a.stream r+104,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x13).map fun a => (a+104#64,8)) = _
    rw [p41_13]; rfl
  have p42_2 : m42.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m42,m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p42_16 : m42.regs.get? .x16 = some (r.free.bytes) := by
    simp (disch := decide) only [m42,m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok42 : c.writable (c.frame+144) := (.inl ⟨144,by decide,by decide,by decide,rfl⟩)
  let m43 := storeAdvanced p c.base 42 m42 (c.frame+144) (r.free.bytes)
  obtain ⟨h42,l43⟩ := l42.store (j:=43) (ptr:=c.frame) (a:=c.frame+144) (word:=r.free.bytes) e
    (.Regidx 16) (.Regidx 2) 144 rfl ok42 (e.writeAligned _ ok42) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p42_2)) (reg16 _ _ ((prepare_read (by decide)).trans p42_16)) rfl
  have r42 : Recorded c (event c.base 42 (some (c.frame+144,8))) m42 m43 := by
    apply h42.recorded
    change event c.base 42 ((m42.regs.get? .x2).map fun a => (a+144#64,8)) = _
    rw [p42_2]; rfl
  have fr40 : Same c p s m40 := Same.advance h.frame c.base 39 .x16 (r.free.tail)
  have fr41 : Same c p s m41 := store_frame e fr40 ok40
  have fr42 : Same c p s m42 := Same.advance fr41 c.base 41 .x16 (r.free.bytes)
  have fr43 : Same c p s m43 := store_frame e fr42 ok42
  have mem : view p m43 = (((view p t).write64 (c.frame+136) (r.free.tail)).write64 (c.frame+144) (r.free.bytes)) := by
    simp only [m43,m42,m41,m40,m39,kept_view,store_view e]
  have saved : Slots c s (view p m43) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 136 (by decide) (by decide) (by decide) (r.free.tail)) 144 (by decide) (by decide) (by decide) (r.free.bytes))
  refine ⟨m43,(r39 (r40 (r41 (r42 (.done _))))),⟨⟨l43.stable,fr43,saved⟩,l43.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m43,m42,m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]


end Libp2p.ConnTeardown.RISCV64
