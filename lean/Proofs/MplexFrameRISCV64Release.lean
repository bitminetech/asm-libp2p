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

theorem selectStream (e : Boundary c p s)
    (h : At c p s t (c.base+364))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val90 : (view p t).read64 (c.frame+88) = lookup c.a.q)
    (val93 : (view p t).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment c.base c.caller t (selectStreamEvents c) u ∧ At c p s u (c.base+392) ∧
      (view p u) = ((((view p t).write64 (c.frame+64) (lookup c.a.q)).write64 (c.frame+240) (word (offset c.a.q))).write64 (c.frame+248) ((1#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (c.a.row) := by
  have addr : lookup c.a.q + c.a.state = c.a.row := BitVec.add_comm _ _
  let m91 := t
  have l91 : Live c p s m91 91 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p91_2 : m91.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok91 : c.access (c.frame+88) 8 := ⟨rfl,(.inl ⟨88,by decide,by decide,by decide,rfl⟩)⟩
  have value91 : loadWord p m91 (c.frame+88) = lookup c.a.q := by
    rw [readView]
    simp only [m91,kept_view,store_view e]
    exact val90
  let m92 := advanceRegister c.base 91 m91 .x15 (lookup c.a.q)
  obtain ⟨h91,l92⟩ := l91.load (j:=92) (ptr:=c.frame) (a:=c.frame+88) (word:=lookup c.a.q) e
    (.Regidx 2) (.Regidx 15) 88 .x15 id rfl ok91 (e.readAligned _ _ ok91) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p91_2)) value91 put15 rfl (by decide) rfl
  have r91 : Recorded c (event c.base 91 (some (c.frame+88,8))) m91 m92 := by
    apply h91.recorded
    change event c.base 91 ((m91.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p91_2]; rfl
  have p92_2 : m92.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p92_15 : m92.regs.get? .x15 = some (lookup c.a.q) := by
    simp (disch := decide) only [m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok92 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m93 := storeAdvanced p c.base 92 m92 (c.frame+64) (lookup c.a.q)
  obtain ⟨h92,l93⟩ := l92.store (j:=93) (ptr:=c.frame) (a:=c.frame+64) (word:=lookup c.a.q) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok92 (e.writeAligned _ ok92) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p92_2)) (reg15 _ _ ((prepare_read (by decide)).trans p92_15)) rfl
  have r92 : Recorded c (event c.base 92 (some (c.frame+64,8))) m92 m93 := by
    apply h92.recorded
    change event c.base 92 ((m92.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p92_2]; rfl
  have p93_15 : m93.regs.get? .x15 = some (lookup c.a.q) := by
    simp (disch := decide) only [m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p93_10 : m93.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ex93 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 93 m93) _ (.Regidx 15) (.Regidx 10) (.Regidx 15) .ADD (lookup c.a.q) (c.a.state)
    (reg15 _ _ ((prepare_read (by decide)).trans p93_15)) (reg10 _ _ ((prepare_read (by decide)).trans p93_10)) (put15 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex93
  let m94 := advanceRegister c.base 93 m93 .x15 (c.a.row)
  obtain ⟨h93,l94⟩ := l93.writeReg (j:=94) e .x15 (c.a.row) rfl (by decide) rfl ex93
  have r93 : Recorded c (event c.base 93) m93 m94 := h93.recorded rfl
  have p94_2 : m94.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok94 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value94 : loadWord p m94 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m94,m93,m92,m91,kept_view,store_view e]
    rw [savedWord e _ (c.frame+64) (c.frame+48) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val93
  let m95 := advanceRegister c.base 94 m94 .x16 (word (offset c.a.q))
  obtain ⟨h94,l95⟩ := l94.load (j:=95) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 2) (.Regidx 16) 48 .x16 id rfl ok94 (e.readAligned _ _ ok94) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p94_2)) value94 put16 rfl (by decide) rfl
  have r94 : Recorded c (event c.base 94 (some (c.frame+48,8))) m94 m95 := by
    apply h94.recorded
    change event c.base 94 ((m94.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p94_2]; rfl
  have p95_2 : m95.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p95_16 : m95.regs.get? .x16 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok95 : c.writable (c.frame+240) := (.inl ⟨240,by decide,by decide,by decide,rfl⟩)
  let m96 := storeAdvanced p c.base 95 m95 (c.frame+240) (word (offset c.a.q))
  obtain ⟨h95,l96⟩ := l95.store (j:=96) (ptr:=c.frame) (a:=c.frame+240) (word:=word (offset c.a.q)) e
    (.Regidx 16) (.Regidx 2) 240 rfl ok95 (e.writeAligned _ ok95) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p95_2)) (reg16 _ _ ((prepare_read (by decide)).trans p95_16)) rfl
  have r95 : Recorded c (event c.base 95 (some (c.frame+240,8))) m95 m96 := by
    apply h95.recorded
    change event c.base 95 ((m95.regs.get? .x2).map fun a => (a+240#64,8)) = _
    rw [p95_2]; rfl
  have ex96 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 96 m96) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 1
    rfl (put16 _ _)
  let m97 := advanceRegister c.base 96 m96 .x16 ((1#64))
  obtain ⟨h96,l97⟩ := l96.writeReg (j:=97) e .x16 ((1#64)) rfl (by decide) rfl ex96
  have r96 : Recorded c (event c.base 96) m96 m97 := h96.recorded rfl
  have p97_2 : m97.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m97,m96,m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p97_16 : m97.regs.get? .x16 = some ((1#64)) := by
    simp (disch := decide) only [m97,m96,m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok97 : c.writable (c.frame+248) := (.inl ⟨248,by decide,by decide,by decide,rfl⟩)
  let m98 := storeAdvanced p c.base 97 m97 (c.frame+248) ((1#64))
  obtain ⟨h97,l98⟩ := l97.store (j:=98) (ptr:=c.frame) (a:=c.frame+248) (word:=(1#64)) e
    (.Regidx 16) (.Regidx 2) 248 rfl ok97 (e.writeAligned _ ok97) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p97_2)) (reg16 _ _ ((prepare_read (by decide)).trans p97_16)) rfl
  have r97 : Recorded c (event c.base 97 (some (c.frame+248,8))) m97 m98 := by
    apply h97.recorded
    change event c.base 97 ((m97.regs.get? .x2).map fun a => (a+248#64,8)) = _
    rw [p97_2]; rfl
  have fr92 : Same c p s m92 := Same.advance h.frame c.base 91 .x15 (lookup c.a.q)
  have fr93 : Same c p s m93 := store_frame e fr92 ok92
  have fr94 : Same c p s m94 := Same.advance fr93 c.base 93 .x15 (c.a.row)
  have fr95 : Same c p s m95 := Same.advance fr94 c.base 94 .x16 (word (offset c.a.q))
  have fr96 : Same c p s m96 := store_frame e fr95 ok95
  have fr97 : Same c p s m97 := Same.advance fr96 c.base 96 .x16 ((1#64))
  have fr98 : Same c p s m98 := store_frame e fr97 ok97
  have mem : view p m98 = ((((view p t).write64 (c.frame+64) (lookup c.a.q)).write64 (c.frame+240) (word (offset c.a.q))).write64 (c.frame+248) ((1#64))) := by
    simp only [m98,m97,m96,m95,m94,m93,m92,m91,kept_view,store_view e]
  have saved : Slots c s (view p m98) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (lookup c.a.q)) 240 (by decide) (by decide) (by decide) (word (offset c.a.q))) 248 (by decide) (by decide) (by decide) ((1#64)))
  refine ⟨m98,(r91 (r92 (r93 (r94 (r95 (r96 (r97 (.done _)))))))),⟨⟨l98.stable,fr98,saved⟩,l98.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m98,m97,m96,m95,m94,m93,m92,m91,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]


theorem setHandle (e : Boundary c p s)
    (h : At c p s t (c.base+392))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (c.a.row))
    (fit0 : ∀ y, covers (c.a.row) 8 y → covers c.a.state c.a.extent y)
    (val97 : (view p t).read64 (c.a.row) = y)
    (fit1480 : ∀ y, covers (c.a.connection+1480) 8 y → covers c.a.state c.a.extent y)
    (val103 : (view p t).read64 (c.a.connection+1480) = v) :
    ∃ u, Segment c.base c.caller t (setHandleEvents c) u ∧ At c p s u (c.base+420) ∧
      (view p u) = (((view p t).write64 (c.frame+224) (((y <<< 32) ||| x))).write64 (c.frame+232) ((7#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (c.a.row) ∧
      u.regs.get? .x16 = some (v) := by
  let m98 := t
  have l98 : Live c p s m98 98 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p98_15 : m98.regs.get? .x15 = some (c.a.row) := by
    simp (disch := decide) only [m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok98 : c.access (c.a.row) 8 := ⟨rfl,(.inr (.stateWord fit0))⟩
  have value98 : loadWord p m98 (c.a.row) = y := by
    rw [readView]
    simp only [m98,kept_view,store_view e]
    exact val97
  let m99 := advanceRegister c.base 98 m98 .x16 (y)
  obtain ⟨h98,l99⟩ := l98.load (j:=99) (ptr:=c.a.row) (a:=c.a.row) (word:=y) e
    (.Regidx 15) (.Regidx 16) 0 .x16 id rfl ok98 (e.readAligned _ _ ok98) (by change c.a.row + 0#64 = _; simp)
    (reg15 _ _ ((prepare_read (by decide)).trans p98_15)) value98 put16 rfl (by decide) rfl
  have r98 : Recorded c (event c.base 98 (some (c.a.row,8))) m98 m99 := by
    apply h98.recorded
    change event c.base 98 ((m98.regs.get? .x15).map fun a => (a+0#64,8)) = _
    rw [p98_15]; simp
  have p99_16 : m99.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ex99 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 99 m99) _ (.Regidx 16) (.Regidx 16) .SLLI (y) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p99_16)) (put16 _ _)
  let m100 := advanceRegister c.base 99 m99 .x16 ((y <<< 32))
  obtain ⟨h99,l100⟩ := l99.writeReg (j:=100) e .x16 ((y <<< 32)) rfl (by decide) rfl ex99
  have r99 : Recorded c (event c.base 99) m99 m100 := h99.recorded rfl
  have p100_16 : m100.regs.get? .x16 = some ((y <<< 32)) := by
    simp (disch := decide) only [m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p100_13 : m100.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ex100 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 100 m100) _ (.Regidx 16) (.Regidx 13) (.Regidx 16) .OR ((y <<< 32)) (x)
    (reg16 _ _ ((prepare_read (by decide)).trans p100_16)) (reg13 _ _ ((prepare_read (by decide)).trans p100_13)) (put16 _ _)
  let m101 := advanceRegister c.base 100 m100 .x16 (((y <<< 32) ||| x))
  obtain ⟨h100,l101⟩ := l100.writeReg (j:=101) e .x16 (((y <<< 32) ||| x)) rfl (by decide) rfl ex100
  have r100 : Recorded c (event c.base 100) m100 m101 := h100.recorded rfl
  have p101_2 : m101.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m101,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p101_16 : m101.regs.get? .x16 = some (((y <<< 32) ||| x)) := by
    simp (disch := decide) only [m101,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok101 : c.writable (c.frame+224) := (.inl ⟨224,by decide,by decide,by decide,rfl⟩)
  let m102 := storeAdvanced p c.base 101 m101 (c.frame+224) (((y <<< 32) ||| x))
  obtain ⟨h101,l102⟩ := l101.store (j:=102) (ptr:=c.frame) (a:=c.frame+224) (word:=((y <<< 32) ||| x)) e
    (.Regidx 16) (.Regidx 2) 224 rfl ok101 (e.writeAligned _ ok101) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p101_2)) (reg16 _ _ ((prepare_read (by decide)).trans p101_16)) rfl
  have r101 : Recorded c (event c.base 101 (some (c.frame+224,8))) m101 m102 := by
    apply h101.recorded
    change event c.base 101 ((m101.regs.get? .x2).map fun a => (a+224#64,8)) = _
    rw [p101_2]; rfl
  have ex102 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 102 m102) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 7
    rfl (put16 _ _)
  let m103 := advanceRegister c.base 102 m102 .x16 ((7#64))
  obtain ⟨h102,l103⟩ := l102.writeReg (j:=103) e .x16 ((7#64)) rfl (by decide) rfl ex102
  have r102 : Recorded c (event c.base 102) m102 m103 := h102.recorded rfl
  have p103_2 : m103.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m103,m102,m101,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p103_16 : m103.regs.get? .x16 = some ((7#64)) := by
    simp (disch := decide) only [m103,m102,m101,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok103 : c.writable (c.frame+232) := (.inl ⟨232,by decide,by decide,by decide,rfl⟩)
  let m104 := storeAdvanced p c.base 103 m103 (c.frame+232) ((7#64))
  obtain ⟨h103,l104⟩ := l103.store (j:=104) (ptr:=c.frame) (a:=c.frame+232) (word:=(7#64)) e
    (.Regidx 16) (.Regidx 2) 232 rfl ok103 (e.writeAligned _ ok103) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p103_2)) (reg16 _ _ ((prepare_read (by decide)).trans p103_16)) rfl
  have r103 : Recorded c (event c.base 103 (some (c.frame+232,8))) m103 m104 := by
    apply h103.recorded
    change event c.base 103 ((m103.regs.get? .x2).map fun a => (a+232#64,8)) = _
    rw [p103_2]; rfl
  have p104_14 : m104.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m104,m103,m102,m101,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok104 : c.access (c.a.connection+1480) 8 := ⟨rfl,(.inr (.stateWord fit1480))⟩
  have value104 : loadWord p m104 (c.a.connection+1480) = v := by
    rw [readView]
    simp only [m104,m103,m102,m101,m100,m99,m98,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.connection+1480) (keepStore _ _ (p:=c.frame+232) (fun y hx hy => e.stackApart y (e.slot _ ⟨232,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1480) hy))), Unchanged.whole (p:=c.a.connection+1480) (keepStore _ _ (p:=c.frame+224) (fun y hx hy => e.stackApart y (e.slot _ ⟨224,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1480) hy)))]
    exact val103
  let m105 := advanceRegister c.base 104 m104 .x16 (v)
  obtain ⟨h104,l105⟩ := l104.load (j:=105) (ptr:=c.a.connection) (a:=c.a.connection+1480) (word:=v) e
    (.Regidx 14) (.Regidx 16) 1480 .x16 id rfl ok104 (e.readAligned _ _ ok104) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p104_14)) value104 put16 rfl (by decide) rfl
  have r104 : Recorded c (event c.base 104 (some (c.a.connection+1480,8))) m104 m105 := by
    apply h104.recorded
    change event c.base 104 ((m104.regs.get? .x14).map fun a => (a+1480#64,8)) = _
    rw [p104_14]; rfl
  have fr99 : Same c p s m99 := Same.advance h.frame c.base 98 .x16 (y)
  have fr100 : Same c p s m100 := Same.advance fr99 c.base 99 .x16 ((y <<< 32))
  have fr101 : Same c p s m101 := Same.advance fr100 c.base 100 .x16 (((y <<< 32) ||| x))
  have fr102 : Same c p s m102 := store_frame e fr101 ok101
  have fr103 : Same c p s m103 := Same.advance fr102 c.base 102 .x16 ((7#64))
  have fr104 : Same c p s m104 := store_frame e fr103 ok103
  have fr105 : Same c p s m105 := Same.advance fr104 c.base 104 .x16 (v)
  have mem : view p m105 = (((view p t).write64 (c.frame+224) (((y <<< 32) ||| x))).write64 (c.frame+232) ((7#64))) := by
    simp only [m105,m104,m103,m102,m101,m100,m99,m98,kept_view,store_view e]
  have saved : Slots c s (view p m105) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 224 (by decide) (by decide) (by decide) (((y <<< 32) ||| x))) 232 (by decide) (by decide) (by decide) ((7#64)))
  refine ⟨m105,(r98 (r99 (r100 (r101 (r102 (r103 (r104 (.done _)))))))),⟨⟨l105.stable,fr105,saved⟩,l105.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m105,m104,m103,m102,m101,m100,m99,m98,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]


theorem setRelease (e : Boundary c p s)
    (h : At c p s t (c.base+428))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (v))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (c.a.row))
    (fit312 : ∀ y, covers (c.a.row+312) 8 y → covers c.a.state c.a.extent y)
    (val107 : (view p t).read64 (c.a.row+312) = x)
    (fit288 : ∀ y, covers (c.a.row+288) 8 y → covers c.a.state c.a.extent y)
    (val109 : (view p t).read64 (c.a.row+288) = y) :
    ∃ u, Segment c.base c.caller t (setReleaseEvents c) u ∧ At c p s u (c.base+452) ∧
      (view p u) = ((((view p t).write64 (c.frame+88) (v)).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  let m107 := t
  have l107 : Live c p s m107 107 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p107_2 : m107.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m107,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p107_13 : m107.regs.get? .x13 = some (v) := by
    simp (disch := decide) only [m107,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok107 : c.writable (c.frame+88) := (.inl ⟨88,by decide,by decide,by decide,rfl⟩)
  let m108 := storeAdvanced p c.base 107 m107 (c.frame+88) (v)
  obtain ⟨h107,l108⟩ := l107.store (j:=108) (ptr:=c.frame) (a:=c.frame+88) (word:=v) e
    (.Regidx 13) (.Regidx 2) 88 rfl ok107 (e.writeAligned _ ok107) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p107_2)) (reg13 _ _ ((prepare_read (by decide)).trans p107_13)) rfl
  have r107 : Recorded c (event c.base 107 (some (c.frame+88,8))) m107 m108 := by
    apply h107.recorded
    change event c.base 107 ((m107.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p107_2]; rfl
  have p108_15 : m108.regs.get? .x15 = some (c.a.row) := by
    simp (disch := decide) only [m108,m107,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ex108 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 108 m108) _ (.Regidx 15) (.Regidx 13) .ADDI (c.a.row) 0
    (reg15 _ _ ((prepare_read (by decide)).trans p108_15)) (put13 _ _)
  have same108 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.row) 0 = c.a.row := by
    change c.a.row + 0#64 = _
    simp
  rw [same108] at ex108
  let m109 := advanceRegister c.base 108 m108 .x13 (c.a.row)
  obtain ⟨h108,l109⟩ := l108.writeReg (j:=109) e .x13 (c.a.row) rfl (by decide) rfl ex108
  have r108 : Recorded c (event c.base 108) m108 m109 := h108.recorded rfl
  have p109_13 : m109.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m109,m108,m107,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok109 : c.access (c.a.row+312) 8 := ⟨rfl,(.inr (.stateWord fit312))⟩
  have value109 : loadWord p m109 (c.a.row+312) = x := by
    rw [readView]
    simp only [m109,m108,m107,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row+312) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit312) hy)))]
    exact val107
  let m110 := advanceRegister c.base 109 m109 .x16 (x)
  obtain ⟨h109,l110⟩ := l109.load (j:=110) (ptr:=c.a.row) (a:=c.a.row+312) (word:=x) e
    (.Regidx 13) (.Regidx 16) 312 .x16 id rfl ok109 (e.readAligned _ _ ok109) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p109_13)) value109 put16 rfl (by decide) rfl
  have r109 : Recorded c (event c.base 109 (some (c.a.row+312,8))) m109 m110 := by
    apply h109.recorded
    change event c.base 109 ((m109.regs.get? .x13).map fun a => (a+312#64,8)) = _
    rw [p109_13]; rfl
  have p110_2 : m110.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m110,m109,m108,m107,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p110_16 : m110.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m110,m109,m108,m107,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok110 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m111 := storeAdvanced p c.base 110 m110 (c.frame+72) (x)
  obtain ⟨h110,l111⟩ := l110.store (j:=111) (ptr:=c.frame) (a:=c.frame+72) (word:=x) e
    (.Regidx 16) (.Regidx 2) 72 rfl ok110 (e.writeAligned _ ok110) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p110_2)) (reg16 _ _ ((prepare_read (by decide)).trans p110_16)) rfl
  have r110 : Recorded c (event c.base 110 (some (c.frame+72,8))) m110 m111 := by
    apply h110.recorded
    change event c.base 110 ((m110.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p110_2]; rfl
  have p111_13 : m111.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m111,m110,m109,m108,m107,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok111 : c.access (c.a.row+288) 8 := ⟨rfl,(.inr (.stateWord fit288))⟩
  have value111 : loadWord p m111 (c.a.row+288) = y := by
    rw [readView]
    simp only [m111,m110,m109,m108,m107,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row+288) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit288) hy))), Unchanged.whole (p:=c.a.row+288) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit288) hy)))]
    exact val109
  let m112 := advanceRegister c.base 111 m111 .x16 (y)
  obtain ⟨h111,l112⟩ := l111.load (j:=112) (ptr:=c.a.row) (a:=c.a.row+288) (word:=y) e
    (.Regidx 13) (.Regidx 16) 288 .x16 id rfl ok111 (e.readAligned _ _ ok111) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p111_13)) value111 put16 rfl (by decide) rfl
  have r111 : Recorded c (event c.base 111 (some (c.a.row+288,8))) m111 m112 := by
    apply h111.recorded
    change event c.base 111 ((m111.regs.get? .x13).map fun a => (a+288#64,8)) = _
    rw [p111_13]; rfl
  have p112_2 : m112.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p112_16 : m112.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok112 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,by decide,rfl⟩)
  let m113 := storeAdvanced p c.base 112 m112 (c.frame+80) (y)
  obtain ⟨h112,l113⟩ := l112.store (j:=113) (ptr:=c.frame) (a:=c.frame+80) (word:=y) e
    (.Regidx 16) (.Regidx 2) 80 rfl ok112 (e.writeAligned _ ok112) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p112_2)) (reg16 _ _ ((prepare_read (by decide)).trans p112_16)) rfl
  have r112 : Recorded c (event c.base 112 (some (c.frame+80,8))) m112 m113 := by
    apply h112.recorded
    change event c.base 112 ((m112.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p112_2]; rfl
  have fr108 : Same c p s m108 := store_frame e h.frame ok107
  have fr109 : Same c p s m109 := Same.advance fr108 c.base 108 .x13 (c.a.row)
  have fr110 : Same c p s m110 := Same.advance fr109 c.base 109 .x16 (x)
  have fr111 : Same c p s m111 := store_frame e fr110 ok110
  have fr112 : Same c p s m112 := Same.advance fr111 c.base 111 .x16 (y)
  have fr113 : Same c p s m113 := store_frame e fr112 ok112
  have mem : view p m113 = ((((view p t).write64 (c.frame+88) (v)).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) := by
    simp only [m113,m112,m111,m110,m109,m108,m107,kept_view,store_view e]
  have saved : Slots c s (view p m113) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) (v)) 72 (by decide) (by decide) (by decide) (x)) 80 (by decide) (by decide) (by decide) (y))
  refine ⟨m113,(r107 (r108 (r109 (r110 (r111 (r112 (.done _))))))),⟨⟨l113.stable,fr113,saved⟩,l113.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m113,m112,m111,m110,m109,m108,m107,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]


theorem copyConn (e : Boundary c p s)
    (h : At c p s t (c.base+452))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val111 : (view p t).read64 (c.frame+48) = word (offset c.a.q))
    (fit1528 : ∀ y, covers (c.a.connection+1528) 8 y → covers c.a.state c.a.extent y)
    (val115 : (view p t).read64 (c.a.connection+1528) = c.a.q.finish.kill.free.live)
    (fit1544 : ∀ y, covers (c.a.connection+1544) 8 y → covers c.a.state c.a.extent y)
    (val117 : (view p t).read64 (c.a.connection+1544) = c.a.q.finish.kill.free.cursor) :
    ∃ u, Segment c.base c.caller t (copyConnEvents c) u ∧ At c p s u (c.base+484) ∧
      (view p u) = (((((view p t).write64 (c.frame+96) (word (offset c.a.q))).write64 (c.frame+104) ((word (offset c.a.q) + 1520))).write64 (c.frame+176) (c.a.q.finish.kill.free.live)).write64 (c.frame+184) (c.a.q.finish.kill.free.cursor)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) := by
  let m113 := t
  have l113 : Live c p s m113 113 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p113_2 : m113.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok113 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value113 : loadWord p m113 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m113,kept_view,store_view e]
    exact val111
  let m114 := advanceRegister c.base 113 m113 .x16 (word (offset c.a.q))
  obtain ⟨h113,l114⟩ := l113.load (j:=114) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 2) (.Regidx 16) 48 .x16 id rfl ok113 (e.readAligned _ _ ok113) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p113_2)) value113 put16 rfl (by decide) rfl
  have r113 : Recorded c (event c.base 113 (some (c.frame+48,8))) m113 m114 := by
    apply h113.recorded
    change event c.base 113 ((m113.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p113_2]; rfl
  have p114_2 : m114.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p114_16 : m114.regs.get? .x16 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok114 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,by decide,rfl⟩)
  let m115 := storeAdvanced p c.base 114 m114 (c.frame+96) (word (offset c.a.q))
  obtain ⟨h114,l115⟩ := l114.store (j:=115) (ptr:=c.frame) (a:=c.frame+96) (word:=word (offset c.a.q)) e
    (.Regidx 16) (.Regidx 2) 96 rfl ok114 (e.writeAligned _ ok114) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p114_2)) (reg16 _ _ ((prepare_read (by decide)).trans p114_16)) rfl
  have r114 : Recorded c (event c.base 114 (some (c.frame+96,8))) m114 m115 := by
    apply h114.recorded
    change event c.base 114 ((m114.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p114_2]; rfl
  have p115_16 : m115.regs.get? .x16 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m115,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ex115 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 115 m115) _ (.Regidx 16) (.Regidx 16) .ADDI (word (offset c.a.q)) 1520
    (reg16 _ _ ((prepare_read (by decide)).trans p115_16)) (put16 _ _)
  let m116 := advanceRegister c.base 115 m115 .x16 ((word (offset c.a.q) + 1520))
  obtain ⟨h115,l116⟩ := l115.writeReg (j:=116) e .x16 ((word (offset c.a.q) + 1520)) rfl (by decide) rfl ex115
  have r115 : Recorded c (event c.base 115) m115 m116 := h115.recorded rfl
  have p116_2 : m116.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m116,m115,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p116_16 : m116.regs.get? .x16 = some ((word (offset c.a.q) + 1520)) := by
    simp (disch := decide) only [m116,m115,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok116 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,by decide,rfl⟩)
  let m117 := storeAdvanced p c.base 116 m116 (c.frame+104) ((word (offset c.a.q) + 1520))
  obtain ⟨h116,l117⟩ := l116.store (j:=117) (ptr:=c.frame) (a:=c.frame+104) (word:=(word (offset c.a.q) + 1520)) e
    (.Regidx 16) (.Regidx 2) 104 rfl ok116 (e.writeAligned _ ok116) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p116_2)) (reg16 _ _ ((prepare_read (by decide)).trans p116_16)) rfl
  have r116 : Recorded c (event c.base 116 (some (c.frame+104,8))) m116 m117 := by
    apply h116.recorded
    change event c.base 116 ((m116.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p116_2]; rfl
  have p117_14 : m117.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m117,m116,m115,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok117 : c.access (c.a.connection+1528) 8 := ⟨rfl,(.inr (.stateWord fit1528))⟩
  have value117 : loadWord p m117 (c.a.connection+1528) = c.a.q.finish.kill.free.live := by
    rw [readView]
    simp only [m117,m116,m115,m114,m113,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.connection+1528) (keepStore _ _ (p:=c.frame+104) (fun y hx hy => e.stackApart y (e.slot _ ⟨104,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1528) hy))), Unchanged.whole (p:=c.a.connection+1528) (keepStore _ _ (p:=c.frame+96) (fun y hx hy => e.stackApart y (e.slot _ ⟨96,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1528) hy)))]
    exact val115
  let m118 := advanceRegister c.base 117 m117 .x16 (c.a.q.finish.kill.free.live)
  obtain ⟨h117,l118⟩ := l117.load (j:=118) (ptr:=c.a.connection) (a:=c.a.connection+1528) (word:=c.a.q.finish.kill.free.live) e
    (.Regidx 14) (.Regidx 16) 1528 .x16 id rfl ok117 (e.readAligned _ _ ok117) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p117_14)) value117 put16 rfl (by decide) rfl
  have r117 : Recorded c (event c.base 117 (some (c.a.connection+1528,8))) m117 m118 := by
    apply h117.recorded
    change event c.base 117 ((m117.regs.get? .x14).map fun a => (a+1528#64,8)) = _
    rw [p117_14]; rfl
  have p118_2 : m118.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m118,m117,m116,m115,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p118_16 : m118.regs.get? .x16 = some (c.a.q.finish.kill.free.live) := by
    simp (disch := decide) only [m118,m117,m116,m115,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok118 : c.writable (c.frame+176) := (.inl ⟨176,by decide,by decide,by decide,rfl⟩)
  let m119 := storeAdvanced p c.base 118 m118 (c.frame+176) (c.a.q.finish.kill.free.live)
  obtain ⟨h118,l119⟩ := l118.store (j:=119) (ptr:=c.frame) (a:=c.frame+176) (word:=c.a.q.finish.kill.free.live) e
    (.Regidx 16) (.Regidx 2) 176 rfl ok118 (e.writeAligned _ ok118) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p118_2)) (reg16 _ _ ((prepare_read (by decide)).trans p118_16)) rfl
  have r118 : Recorded c (event c.base 118 (some (c.frame+176,8))) m118 m119 := by
    apply h118.recorded
    change event c.base 118 ((m118.regs.get? .x2).map fun a => (a+176#64,8)) = _
    rw [p118_2]; rfl
  have p119_14 : m119.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m119,m118,m117,m116,m115,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok119 : c.access (c.a.connection+1544) 8 := ⟨rfl,(.inr (.stateWord fit1544))⟩
  have value119 : loadWord p m119 (c.a.connection+1544) = c.a.q.finish.kill.free.cursor := by
    rw [readView]
    simp only [m119,m118,m117,m116,m115,m114,m113,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+176) (fun y hx hy => e.stackApart y (e.slot _ ⟨176,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy))), Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+104) (fun y hx hy => e.stackApart y (e.slot _ ⟨104,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy))), Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+96) (fun y hx hy => e.stackApart y (e.slot _ ⟨96,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy)))]
    exact val117
  let m120 := advanceRegister c.base 119 m119 .x16 (c.a.q.finish.kill.free.cursor)
  obtain ⟨h119,l120⟩ := l119.load (j:=120) (ptr:=c.a.connection) (a:=c.a.connection+1544) (word:=c.a.q.finish.kill.free.cursor) e
    (.Regidx 14) (.Regidx 16) 1544 .x16 id rfl ok119 (e.readAligned _ _ ok119) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p119_14)) value119 put16 rfl (by decide) rfl
  have r119 : Recorded c (event c.base 119 (some (c.a.connection+1544,8))) m119 m120 := by
    apply h119.recorded
    change event c.base 119 ((m119.regs.get? .x14).map fun a => (a+1544#64,8)) = _
    rw [p119_14]; rfl
  have p120_2 : m120.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m120,m119,m118,m117,m116,m115,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p120_16 : m120.regs.get? .x16 = some (c.a.q.finish.kill.free.cursor) := by
    simp (disch := decide) only [m120,m119,m118,m117,m116,m115,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok120 : c.writable (c.frame+184) := (.inl ⟨184,by decide,by decide,by decide,rfl⟩)
  let m121 := storeAdvanced p c.base 120 m120 (c.frame+184) (c.a.q.finish.kill.free.cursor)
  obtain ⟨h120,l121⟩ := l120.store (j:=121) (ptr:=c.frame) (a:=c.frame+184) (word:=c.a.q.finish.kill.free.cursor) e
    (.Regidx 16) (.Regidx 2) 184 rfl ok120 (e.writeAligned _ ok120) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p120_2)) (reg16 _ _ ((prepare_read (by decide)).trans p120_16)) rfl
  have r120 : Recorded c (event c.base 120 (some (c.frame+184,8))) m120 m121 := by
    apply h120.recorded
    change event c.base 120 ((m120.regs.get? .x2).map fun a => (a+184#64,8)) = _
    rw [p120_2]; rfl
  have fr114 : Same c p s m114 := Same.advance h.frame c.base 113 .x16 (word (offset c.a.q))
  have fr115 : Same c p s m115 := store_frame e fr114 ok114
  have fr116 : Same c p s m116 := Same.advance fr115 c.base 115 .x16 ((word (offset c.a.q) + 1520))
  have fr117 : Same c p s m117 := store_frame e fr116 ok116
  have fr118 : Same c p s m118 := Same.advance fr117 c.base 117 .x16 (c.a.q.finish.kill.free.live)
  have fr119 : Same c p s m119 := store_frame e fr118 ok118
  have fr120 : Same c p s m120 := Same.advance fr119 c.base 119 .x16 (c.a.q.finish.kill.free.cursor)
  have fr121 : Same c p s m121 := store_frame e fr120 ok120
  have mem : view p m121 = (((((view p t).write64 (c.frame+96) (word (offset c.a.q))).write64 (c.frame+104) ((word (offset c.a.q) + 1520))).write64 (c.frame+176) (c.a.q.finish.kill.free.live)).write64 (c.frame+184) (c.a.q.finish.kill.free.cursor)) := by
    simp only [m121,m120,m119,m118,m117,m116,m115,m114,m113,kept_view,store_view e]
  have saved : Slots c s (view p m121) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (word (offset c.a.q))) 104 (by decide) (by decide) (by decide) ((word (offset c.a.q) + 1520))) 176 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.live)) 184 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.cursor))
  refine ⟨m121,(r113 (r114 (r115 (r116 (r117 (r118 (r119 (r120 (.done _))))))))),⟨⟨l121.stable,fr121,saved⟩,l121.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m121,m120,m119,m118,m117,m116,m115,m114,m113,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]


end Libp2p.MplexFrame.RISCV64
