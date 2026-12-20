import Models.YamuxFrameRISCV64Events
import Proofs.YamuxFrameRISCV64Scratch
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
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
    (h : At c p s t (c.base+444))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val109 : (view p t).read64 (c.frame+88) = lookup c.a.q)
    (val112 : (view p t).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment c.base c.caller t (selectStreamEvents c) u ∧ At c p s u (c.base+472) ∧
      (view p u) = ((((view p t).write64 (c.frame+64) (lookup c.a.q)).write64 (c.frame+240) (word (offset c.a.q))).write64 (c.frame+248) ((1#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (c.a.row) := by
  have addr : lookup c.a.q + c.a.state = c.a.row := BitVec.add_comm _ _
  let m111 := t
  have l111 : Live c p s m111 111 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p111_2 : m111.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok111 : c.access (c.frame+88) 8 := ⟨rfl,(.inl ⟨88,by decide,by decide,by decide,rfl⟩)⟩
  have value111 : loadWord p m111 (c.frame+88) = lookup c.a.q := by
    rw [readView]
    simp only [m111,kept_view,store_view e]
    exact val109
  let m112 := advanceRegister c.base 111 m111 .x15 (lookup c.a.q)
  obtain ⟨h111,l112⟩ := l111.load (j:=112) (ptr:=c.frame) (a:=c.frame+88) (word:=lookup c.a.q) e
    (.Regidx 2) (.Regidx 15) 88 .x15 id rfl ok111 (e.readAligned _ _ ok111) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p111_2)) value111 put15 rfl (by decide) rfl
  have r111 : Recorded c (event c.base 111 (some (c.frame+88,8))) m111 m112 := by
    apply h111.recorded
    change event c.base 111 ((m111.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p111_2]; rfl
  have p112_2 : m112.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p112_15 : m112.regs.get? .x15 = some (lookup c.a.q) := by
    simp (disch := decide) only [m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok112 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m113 := storeAdvanced p c.base 112 m112 (c.frame+64) (lookup c.a.q)
  obtain ⟨h112,l113⟩ := l112.store (j:=113) (ptr:=c.frame) (a:=c.frame+64) (word:=lookup c.a.q) e
    (.Regidx 15) (.Regidx 2) 64 rfl ok112 (e.writeAligned _ ok112) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p112_2)) (reg15 _ _ ((prepare_read (by decide)).trans p112_15)) rfl
  have r112 : Recorded c (event c.base 112 (some (c.frame+64,8))) m112 m113 := by
    apply h112.recorded
    change event c.base 112 ((m112.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p112_2]; rfl
  have p113_15 : m113.regs.get? .x15 = some (lookup c.a.q) := by
    simp (disch := decide) only [m113,m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p113_10 : m113.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m113,m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ex113 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 113 m113) _ (.Regidx 15) (.Regidx 10) (.Regidx 15) .ADD (lookup c.a.q) (c.a.state)
    (reg15 _ _ ((prepare_read (by decide)).trans p113_15)) (reg10 _ _ ((prepare_read (by decide)).trans p113_10)) (put15 _ _)
  simp only [BehaviourPenalty.RISCV64.registerResult,addr] at ex113
  let m114 := advanceRegister c.base 113 m113 .x15 (c.a.row)
  obtain ⟨h113,l114⟩ := l113.writeReg (j:=114) e .x15 (c.a.row) rfl (by decide) rfl ex113
  have r113 : Recorded c (event c.base 113) m113 m114 := h113.recorded rfl
  have p114_2 : m114.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m114,m113,m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok114 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value114 : loadWord p m114 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m114,m113,m112,m111,kept_view,store_view e]
    rw [savedWord e _ (c.frame+64) (c.frame+48) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val112
  let m115 := advanceRegister c.base 114 m114 .x16 (word (offset c.a.q))
  obtain ⟨h114,l115⟩ := l114.load (j:=115) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 2) (.Regidx 16) 48 .x16 id rfl ok114 (e.readAligned _ _ ok114) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p114_2)) value114 put16 rfl (by decide) rfl
  have r114 : Recorded c (event c.base 114 (some (c.frame+48,8))) m114 m115 := by
    apply h114.recorded
    change event c.base 114 ((m114.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p114_2]; rfl
  have p115_2 : m115.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m115,m114,m113,m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p115_16 : m115.regs.get? .x16 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m115,m114,m113,m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok115 : c.writable (c.frame+240) := (.inl ⟨240,by decide,by decide,by decide,rfl⟩)
  let m116 := storeAdvanced p c.base 115 m115 (c.frame+240) (word (offset c.a.q))
  obtain ⟨h115,l116⟩ := l115.store (j:=116) (ptr:=c.frame) (a:=c.frame+240) (word:=word (offset c.a.q)) e
    (.Regidx 16) (.Regidx 2) 240 rfl ok115 (e.writeAligned _ ok115) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p115_2)) (reg16 _ _ ((prepare_read (by decide)).trans p115_16)) rfl
  have r115 : Recorded c (event c.base 115 (some (c.frame+240,8))) m115 m116 := by
    apply h115.recorded
    change event c.base 115 ((m115.regs.get? .x2).map fun a => (a+240#64,8)) = _
    rw [p115_2]; rfl
  have ex116 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 116 m116) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 1
    rfl (put16 _ _)
  let m117 := advanceRegister c.base 116 m116 .x16 ((1#64))
  obtain ⟨h116,l117⟩ := l116.writeReg (j:=117) e .x16 ((1#64)) rfl (by decide) rfl ex116
  have r116 : Recorded c (event c.base 116) m116 m117 := h116.recorded rfl
  have p117_2 : m117.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m117,m116,m115,m114,m113,m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p117_16 : m117.regs.get? .x16 = some ((1#64)) := by
    simp (disch := decide) only [m117,m116,m115,m114,m113,m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok117 : c.writable (c.frame+248) := (.inl ⟨248,by decide,by decide,by decide,rfl⟩)
  let m118 := storeAdvanced p c.base 117 m117 (c.frame+248) ((1#64))
  obtain ⟨h117,l118⟩ := l117.store (j:=118) (ptr:=c.frame) (a:=c.frame+248) (word:=(1#64)) e
    (.Regidx 16) (.Regidx 2) 248 rfl ok117 (e.writeAligned _ ok117) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p117_2)) (reg16 _ _ ((prepare_read (by decide)).trans p117_16)) rfl
  have r117 : Recorded c (event c.base 117 (some (c.frame+248,8))) m117 m118 := by
    apply h117.recorded
    change event c.base 117 ((m117.regs.get? .x2).map fun a => (a+248#64,8)) = _
    rw [p117_2]; rfl
  have fr112 : Same c p s m112 := Same.advance h.frame c.base 111 .x15 (lookup c.a.q)
  have fr113 : Same c p s m113 := store_frame e fr112 ok112
  have fr114 : Same c p s m114 := Same.advance fr113 c.base 113 .x15 (c.a.row)
  have fr115 : Same c p s m115 := Same.advance fr114 c.base 114 .x16 (word (offset c.a.q))
  have fr116 : Same c p s m116 := store_frame e fr115 ok115
  have fr117 : Same c p s m117 := Same.advance fr116 c.base 116 .x16 ((1#64))
  have fr118 : Same c p s m118 := store_frame e fr117 ok117
  have mem : view p m118 = ((((view p t).write64 (c.frame+64) (lookup c.a.q)).write64 (c.frame+240) (word (offset c.a.q))).write64 (c.frame+248) ((1#64))) := by
    simp only [m118,m117,m116,m115,m114,m113,m112,m111,kept_view,store_view e]
  have saved : Slots c s (view p m118) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (lookup c.a.q)) 240 (by decide) (by decide) (by decide) (word (offset c.a.q))) 248 (by decide) (by decide) (by decide) ((1#64)))
  refine ⟨m118,(r111 (r112 (r113 (r114 (r115 (r116 (r117 (.done _)))))))),⟨⟨l118.stable,fr118,saved⟩,l118.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m118,m117,m116,m115,m114,m113,m112,m111,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]


theorem setHandle (e : Boundary c p s)
    (h : At c p s t (c.base+472))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (x))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (c.a.row))
    (fit0 : ∀ y, covers (c.a.row) 8 y → covers c.a.state c.a.extent y)
    (val116 : (view p t).read64 (c.a.row) = y)
    (fit1480 : ∀ y, covers (c.a.connection+1480) 8 y → covers c.a.state c.a.extent y)
    (val122 : (view p t).read64 (c.a.connection+1480) = v) :
    ∃ u, Segment c.base c.caller t (setHandleEvents c) u ∧ At c p s u (c.base+504) ∧
      (view p u) = (((view p t).write64 (c.frame+224) (((y <<< 32) ||| x))).write64 (c.frame+232) ((7#64))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (x) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some (c.a.row) ∧
      u.regs.get? .x16 = some ((v &&& 8)) := by
  let m118 := t
  have l118 : Live c p s m118 118 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p118_15 : m118.regs.get? .x15 = some (c.a.row) := by
    simp (disch := decide) only [m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok118 : c.access (c.a.row) 8 := ⟨rfl,(.inr (.stateWord fit0))⟩
  have value118 : loadWord p m118 (c.a.row) = y := by
    rw [readView]
    simp only [m118,kept_view,store_view e]
    exact val116
  let m119 := advanceRegister c.base 118 m118 .x16 (y)
  obtain ⟨h118,l119⟩ := l118.load (j:=119) (ptr:=c.a.row) (a:=c.a.row) (word:=y) e
    (.Regidx 15) (.Regidx 16) 0 .x16 id rfl ok118 (e.readAligned _ _ ok118) (by change c.a.row + 0#64 = _; simp)
    (reg15 _ _ ((prepare_read (by decide)).trans p118_15)) value118 put16 rfl (by decide) rfl
  have r118 : Recorded c (event c.base 118 (some (c.a.row,8))) m118 m119 := by
    apply h118.recorded
    change event c.base 118 ((m118.regs.get? .x15).map fun a => (a+0#64,8)) = _
    rw [p118_15]; simp
  have p119_16 : m119.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ex119 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 119 m119) _ (.Regidx 16) (.Regidx 16) .SLLI (y) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p119_16)) (put16 _ _)
  let m120 := advanceRegister c.base 119 m119 .x16 ((y <<< 32))
  obtain ⟨h119,l120⟩ := l119.writeReg (j:=120) e .x16 ((y <<< 32)) rfl (by decide) rfl ex119
  have r119 : Recorded c (event c.base 119) m119 m120 := h119.recorded rfl
  have p120_16 : m120.regs.get? .x16 = some ((y <<< 32)) := by
    simp (disch := decide) only [m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p120_13 : m120.regs.get? .x13 = some (x) := by
    simp (disch := decide) only [m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ex120 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 120 m120) _ (.Regidx 16) (.Regidx 13) (.Regidx 16) .OR ((y <<< 32)) (x)
    (reg16 _ _ ((prepare_read (by decide)).trans p120_16)) (reg13 _ _ ((prepare_read (by decide)).trans p120_13)) (put16 _ _)
  let m121 := advanceRegister c.base 120 m120 .x16 (((y <<< 32) ||| x))
  obtain ⟨h120,l121⟩ := l120.writeReg (j:=121) e .x16 (((y <<< 32) ||| x)) rfl (by decide) rfl ex120
  have r120 : Recorded c (event c.base 120) m120 m121 := h120.recorded rfl
  have p121_2 : m121.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p121_16 : m121.regs.get? .x16 = some (((y <<< 32) ||| x)) := by
    simp (disch := decide) only [m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok121 : c.writable (c.frame+224) := (.inl ⟨224,by decide,by decide,by decide,rfl⟩)
  let m122 := storeAdvanced p c.base 121 m121 (c.frame+224) (((y <<< 32) ||| x))
  obtain ⟨h121,l122⟩ := l121.store (j:=122) (ptr:=c.frame) (a:=c.frame+224) (word:=((y <<< 32) ||| x)) e
    (.Regidx 16) (.Regidx 2) 224 rfl ok121 (e.writeAligned _ ok121) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p121_2)) (reg16 _ _ ((prepare_read (by decide)).trans p121_16)) rfl
  have r121 : Recorded c (event c.base 121 (some (c.frame+224,8))) m121 m122 := by
    apply h121.recorded
    change event c.base 121 ((m121.regs.get? .x2).map fun a => (a+224#64,8)) = _
    rw [p121_2]; rfl
  have ex122 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 122 m122) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 7
    rfl (put16 _ _)
  let m123 := advanceRegister c.base 122 m122 .x16 ((7#64))
  obtain ⟨h122,l123⟩ := l122.writeReg (j:=123) e .x16 ((7#64)) rfl (by decide) rfl ex122
  have r122 : Recorded c (event c.base 122) m122 m123 := h122.recorded rfl
  have p123_2 : m123.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p123_16 : m123.regs.get? .x16 = some ((7#64)) := by
    simp (disch := decide) only [m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok123 : c.writable (c.frame+232) := (.inl ⟨232,by decide,by decide,by decide,rfl⟩)
  let m124 := storeAdvanced p c.base 123 m123 (c.frame+232) ((7#64))
  obtain ⟨h123,l124⟩ := l123.store (j:=124) (ptr:=c.frame) (a:=c.frame+232) (word:=(7#64)) e
    (.Regidx 16) (.Regidx 2) 232 rfl ok123 (e.writeAligned _ ok123) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p123_2)) (reg16 _ _ ((prepare_read (by decide)).trans p123_16)) rfl
  have r123 : Recorded c (event c.base 123 (some (c.frame+232,8))) m123 m124 := by
    apply h123.recorded
    change event c.base 123 ((m123.regs.get? .x2).map fun a => (a+232#64,8)) = _
    rw [p123_2]; rfl
  have p124_14 : m124.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m124,m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok124 : c.access (c.a.connection+1480) 8 := ⟨rfl,(.inr (.stateWord fit1480))⟩
  have value124 : loadWord p m124 (c.a.connection+1480) = v := by
    rw [readView]
    simp only [m124,m123,m122,m121,m120,m119,m118,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.connection+1480) (keepStore _ _ (p:=c.frame+232) (fun y hx hy => e.stackApart y (e.slot _ ⟨232,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1480) hy))), Unchanged.whole (p:=c.a.connection+1480) (keepStore _ _ (p:=c.frame+224) (fun y hx hy => e.stackApart y (e.slot _ ⟨224,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1480) hy)))]
    exact val122
  let m125 := advanceRegister c.base 124 m124 .x16 (v)
  obtain ⟨h124,l125⟩ := l124.load (j:=125) (ptr:=c.a.connection) (a:=c.a.connection+1480) (word:=v) e
    (.Regidx 14) (.Regidx 16) 1480 .x16 id rfl ok124 (e.readAligned _ _ ok124) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p124_14)) value124 put16 rfl (by decide) rfl
  have r124 : Recorded c (event c.base 124 (some (c.a.connection+1480,8))) m124 m125 := by
    apply h124.recorded
    change event c.base 124 ((m124.regs.get? .x14).map fun a => (a+1480#64,8)) = _
    rw [p124_14]; rfl
  have p125_16 : m125.regs.get? .x16 = some (v) := by
    simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ex125 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 125 m125) _ (.Regidx 16) (.Regidx 16) .ANDI (v) 8
    (reg16 _ _ ((prepare_read (by decide)).trans p125_16)) (put16 _ _)
  let m126 := advanceRegister c.base 125 m125 .x16 ((v &&& 8))
  obtain ⟨h125,l126⟩ := l125.writeReg (j:=126) e .x16 ((v &&& 8)) rfl (by decide) rfl ex125
  have r125 : Recorded c (event c.base 125) m125 m126 := h125.recorded rfl
  have fr119 : Same c p s m119 := Same.advance h.frame c.base 118 .x16 (y)
  have fr120 : Same c p s m120 := Same.advance fr119 c.base 119 .x16 ((y <<< 32))
  have fr121 : Same c p s m121 := Same.advance fr120 c.base 120 .x16 (((y <<< 32) ||| x))
  have fr122 : Same c p s m122 := store_frame e fr121 ok121
  have fr123 : Same c p s m123 := Same.advance fr122 c.base 122 .x16 ((7#64))
  have fr124 : Same c p s m124 := store_frame e fr123 ok123
  have fr125 : Same c p s m125 := Same.advance fr124 c.base 124 .x16 (v)
  have fr126 : Same c p s m126 := Same.advance fr125 c.base 125 .x16 ((v &&& 8))
  have mem : view p m126 = (((view p t).write64 (c.frame+224) (((y <<< 32) ||| x))).write64 (c.frame+232) ((7#64))) := by
    simp only [m126,m125,m124,m123,m122,m121,m120,m119,m118,kept_view,store_view e]
  have saved : Slots c s (view p m126) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 224 (by decide) (by decide) (by decide) (((y <<< 32) ||| x))) 232 (by decide) (by decide) (by decide) ((7#64)))
  refine ⟨m126,(r118 (r119 (r120 (r121 (r122 (r123 (r124 (r125 (.done _))))))))),⟨⟨l126.stable,fr126,saved⟩,l126.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m126,m125,m124,m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]


theorem setRelease (e : Boundary c p s)
    (h : At c p s t (c.base+508))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (v))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (in5 : t.regs.get? .x15 = some (c.a.row))
    (fit312 : ∀ y, covers (c.a.row+312) 8 y → covers c.a.state c.a.extent y)
    (val127 : (view p t).read64 (c.a.row+312) = x)
    (fit288 : ∀ y, covers (c.a.row+288) 8 y → covers c.a.state c.a.extent y)
    (val129 : (view p t).read64 (c.a.row+288) = y) :
    ∃ u, Segment c.base c.caller t (setReleaseEvents c) u ∧ At c p s u (c.base+532) ∧
      (view p u) = ((((view p t).write64 (c.frame+88) (v)).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) ∧
      u.regs.get? .x14 = some (c.a.connection) := by
  let m127 := t
  have l127 : Live c p s m127 127 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p127_2 : m127.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p127_13 : m127.regs.get? .x13 = some (v) := by
    simp (disch := decide) only [m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok127 : c.writable (c.frame+88) := (.inl ⟨88,by decide,by decide,by decide,rfl⟩)
  let m128 := storeAdvanced p c.base 127 m127 (c.frame+88) (v)
  obtain ⟨h127,l128⟩ := l127.store (j:=128) (ptr:=c.frame) (a:=c.frame+88) (word:=v) e
    (.Regidx 13) (.Regidx 2) 88 rfl ok127 (e.writeAligned _ ok127) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p127_2)) (reg13 _ _ ((prepare_read (by decide)).trans p127_13)) rfl
  have r127 : Recorded c (event c.base 127 (some (c.frame+88,8))) m127 m128 := by
    apply h127.recorded
    change event c.base 127 ((m127.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p127_2]; rfl
  have p128_15 : m128.regs.get? .x15 = some (c.a.row) := by
    simp (disch := decide) only [m128,m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ex128 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 128 m128) _ (.Regidx 15) (.Regidx 13) .ADDI (c.a.row) 0
    (reg15 _ _ ((prepare_read (by decide)).trans p128_15)) (put13 _ _)
  have same128 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.row) 0 = c.a.row := by
    change c.a.row + 0#64 = _
    simp
  rw [same128] at ex128
  let m129 := advanceRegister c.base 128 m128 .x13 (c.a.row)
  obtain ⟨h128,l129⟩ := l128.writeReg (j:=129) e .x13 (c.a.row) rfl (by decide) rfl ex128
  have r128 : Recorded c (event c.base 128) m128 m129 := h128.recorded rfl
  have p129_13 : m129.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m129,m128,m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok129 : c.access (c.a.row+312) 8 := ⟨rfl,(.inr (.stateWord fit312))⟩
  have value129 : loadWord p m129 (c.a.row+312) = x := by
    rw [readView]
    simp only [m129,m128,m127,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row+312) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit312) hy)))]
    exact val127
  let m130 := advanceRegister c.base 129 m129 .x16 (x)
  obtain ⟨h129,l130⟩ := l129.load (j:=130) (ptr:=c.a.row) (a:=c.a.row+312) (word:=x) e
    (.Regidx 13) (.Regidx 16) 312 .x16 id rfl ok129 (e.readAligned _ _ ok129) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p129_13)) value129 put16 rfl (by decide) rfl
  have r129 : Recorded c (event c.base 129 (some (c.a.row+312,8))) m129 m130 := by
    apply h129.recorded
    change event c.base 129 ((m129.regs.get? .x13).map fun a => (a+312#64,8)) = _
    rw [p129_13]; rfl
  have p130_2 : m130.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m130,m129,m128,m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p130_16 : m130.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m130,m129,m128,m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok130 : c.writable (c.frame+72) := (.inl ⟨72,by decide,by decide,by decide,rfl⟩)
  let m131 := storeAdvanced p c.base 130 m130 (c.frame+72) (x)
  obtain ⟨h130,l131⟩ := l130.store (j:=131) (ptr:=c.frame) (a:=c.frame+72) (word:=x) e
    (.Regidx 16) (.Regidx 2) 72 rfl ok130 (e.writeAligned _ ok130) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p130_2)) (reg16 _ _ ((prepare_read (by decide)).trans p130_16)) rfl
  have r130 : Recorded c (event c.base 130 (some (c.frame+72,8))) m130 m131 := by
    apply h130.recorded
    change event c.base 130 ((m130.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p130_2]; rfl
  have p131_13 : m131.regs.get? .x13 = some (c.a.row) := by
    simp (disch := decide) only [m131,m130,m129,m128,m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok131 : c.access (c.a.row+288) 8 := ⟨rfl,(.inr (.stateWord fit288))⟩
  have value131 : loadWord p m131 (c.a.row+288) = y := by
    rw [readView]
    simp only [m131,m130,m129,m128,m127,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.row+288) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit288) hy))), Unchanged.whole (p:=c.a.row+288) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit288) hy)))]
    exact val129
  let m132 := advanceRegister c.base 131 m131 .x16 (y)
  obtain ⟨h131,l132⟩ := l131.load (j:=132) (ptr:=c.a.row) (a:=c.a.row+288) (word:=y) e
    (.Regidx 13) (.Regidx 16) 288 .x16 id rfl ok131 (e.readAligned _ _ ok131) rfl
    (reg13 _ _ ((prepare_read (by decide)).trans p131_13)) value131 put16 rfl (by decide) rfl
  have r131 : Recorded c (event c.base 131 (some (c.a.row+288,8))) m131 m132 := by
    apply h131.recorded
    change event c.base 131 ((m131.regs.get? .x13).map fun a => (a+288#64,8)) = _
    rw [p131_13]; rfl
  have p132_2 : m132.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m132,m131,m130,m129,m128,m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have p132_16 : m132.regs.get? .x16 = some (y) := by
    simp (disch := decide) only [m132,m131,m130,m129,m128,m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]
  have ok132 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,by decide,rfl⟩)
  let m133 := storeAdvanced p c.base 132 m132 (c.frame+80) (y)
  obtain ⟨h132,l133⟩ := l132.store (j:=133) (ptr:=c.frame) (a:=c.frame+80) (word:=y) e
    (.Regidx 16) (.Regidx 2) 80 rfl ok132 (e.writeAligned _ ok132) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p132_2)) (reg16 _ _ ((prepare_read (by decide)).trans p132_16)) rfl
  have r132 : Recorded c (event c.base 132 (some (c.frame+80,8))) m132 m133 := by
    apply h132.recorded
    change event c.base 132 ((m132.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p132_2]; rfl
  have fr128 : Same c p s m128 := store_frame e h.frame ok127
  have fr129 : Same c p s m129 := Same.advance fr128 c.base 128 .x13 (c.a.row)
  have fr130 : Same c p s m130 := Same.advance fr129 c.base 129 .x16 (x)
  have fr131 : Same c p s m131 := store_frame e fr130 ok130
  have fr132 : Same c p s m132 := Same.advance fr131 c.base 131 .x16 (y)
  have fr133 : Same c p s m133 := store_frame e fr132 ok132
  have mem : view p m133 = ((((view p t).write64 (c.frame+88) (v)).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) := by
    simp only [m133,m132,m131,m130,m129,m128,m127,kept_view,store_view e]
  have saved : Slots c s (view p m133) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) (v)) 72 (by decide) (by decide) (by decide) (x)) 80 (by decide) (by decide) (by decide) (y))
  refine ⟨m133,(r127 (r128 (r129 (r130 (r131 (r132 (.done _))))))),⟨⟨l133.stable,fr133,saved⟩,l133.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m133,m132,m131,m130,m129,m128,m127,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5]


theorem copyConn (e : Boundary c p s)
    (h : At c p s t (c.base+532))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (c.a.row))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (val131 : (view p t).read64 (c.frame+48) = word (offset c.a.q))
    (fit1528 : ∀ y, covers (c.a.connection+1528) 8 y → covers c.a.state c.a.extent y)
    (val135 : (view p t).read64 (c.a.connection+1528) = c.a.q.finish.kill.free.live)
    (fit1544 : ∀ y, covers (c.a.connection+1544) 8 y → covers c.a.state c.a.extent y)
    (val137 : (view p t).read64 (c.a.connection+1544) = c.a.q.finish.kill.free.cursor) :
    ∃ u, Segment c.base c.caller t (copyConnEvents c) u ∧ At c p s u (c.base+564) ∧
      (view p u) = (((((view p t).write64 (c.frame+96) (word (offset c.a.q))).write64 (c.frame+104) ((word (offset c.a.q) + 1520))).write64 (c.frame+176) (c.a.q.finish.kill.free.live)).write64 (c.frame+184) (c.a.q.finish.kill.free.cursor)) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (c.a.row) := by
  let m133 := t
  have l133 : Live c p s m133 133 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p133_2 : m133.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok133 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value133 : loadWord p m133 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m133,kept_view,store_view e]
    exact val131
  let m134 := advanceRegister c.base 133 m133 .x16 (word (offset c.a.q))
  obtain ⟨h133,l134⟩ := l133.load (j:=134) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 2) (.Regidx 16) 48 .x16 id rfl ok133 (e.readAligned _ _ ok133) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p133_2)) value133 put16 rfl (by decide) rfl
  have r133 : Recorded c (event c.base 133 (some (c.frame+48,8))) m133 m134 := by
    apply h133.recorded
    change event c.base 133 ((m133.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p133_2]; rfl
  have p134_2 : m134.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p134_16 : m134.regs.get? .x16 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok134 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,by decide,rfl⟩)
  let m135 := storeAdvanced p c.base 134 m134 (c.frame+96) (word (offset c.a.q))
  obtain ⟨h134,l135⟩ := l134.store (j:=135) (ptr:=c.frame) (a:=c.frame+96) (word:=word (offset c.a.q)) e
    (.Regidx 16) (.Regidx 2) 96 rfl ok134 (e.writeAligned _ ok134) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p134_2)) (reg16 _ _ ((prepare_read (by decide)).trans p134_16)) rfl
  have r134 : Recorded c (event c.base 134 (some (c.frame+96,8))) m134 m135 := by
    apply h134.recorded
    change event c.base 134 ((m134.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p134_2]; rfl
  have p135_16 : m135.regs.get? .x16 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m135,m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ex135 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 135 m135) _ (.Regidx 16) (.Regidx 16) .ADDI (word (offset c.a.q)) 1520
    (reg16 _ _ ((prepare_read (by decide)).trans p135_16)) (put16 _ _)
  let m136 := advanceRegister c.base 135 m135 .x16 ((word (offset c.a.q) + 1520))
  obtain ⟨h135,l136⟩ := l135.writeReg (j:=136) e .x16 ((word (offset c.a.q) + 1520)) rfl (by decide) rfl ex135
  have r135 : Recorded c (event c.base 135) m135 m136 := h135.recorded rfl
  have p136_2 : m136.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m136,m135,m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p136_16 : m136.regs.get? .x16 = some ((word (offset c.a.q) + 1520)) := by
    simp (disch := decide) only [m136,m135,m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok136 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,by decide,rfl⟩)
  let m137 := storeAdvanced p c.base 136 m136 (c.frame+104) ((word (offset c.a.q) + 1520))
  obtain ⟨h136,l137⟩ := l136.store (j:=137) (ptr:=c.frame) (a:=c.frame+104) (word:=(word (offset c.a.q) + 1520)) e
    (.Regidx 16) (.Regidx 2) 104 rfl ok136 (e.writeAligned _ ok136) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p136_2)) (reg16 _ _ ((prepare_read (by decide)).trans p136_16)) rfl
  have r136 : Recorded c (event c.base 136 (some (c.frame+104,8))) m136 m137 := by
    apply h136.recorded
    change event c.base 136 ((m136.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p136_2]; rfl
  have p137_14 : m137.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m137,m136,m135,m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok137 : c.access (c.a.connection+1528) 8 := ⟨rfl,(.inr (.stateWord fit1528))⟩
  have value137 : loadWord p m137 (c.a.connection+1528) = c.a.q.finish.kill.free.live := by
    rw [readView]
    simp only [m137,m136,m135,m134,m133,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.connection+1528) (keepStore _ _ (p:=c.frame+104) (fun y hx hy => e.stackApart y (e.slot _ ⟨104,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1528) hy))), Unchanged.whole (p:=c.a.connection+1528) (keepStore _ _ (p:=c.frame+96) (fun y hx hy => e.stackApart y (e.slot _ ⟨96,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1528) hy)))]
    exact val135
  let m138 := advanceRegister c.base 137 m137 .x16 (c.a.q.finish.kill.free.live)
  obtain ⟨h137,l138⟩ := l137.load (j:=138) (ptr:=c.a.connection) (a:=c.a.connection+1528) (word:=c.a.q.finish.kill.free.live) e
    (.Regidx 14) (.Regidx 16) 1528 .x16 id rfl ok137 (e.readAligned _ _ ok137) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p137_14)) value137 put16 rfl (by decide) rfl
  have r137 : Recorded c (event c.base 137 (some (c.a.connection+1528,8))) m137 m138 := by
    apply h137.recorded
    change event c.base 137 ((m137.regs.get? .x14).map fun a => (a+1528#64,8)) = _
    rw [p137_14]; rfl
  have p138_2 : m138.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m138,m137,m136,m135,m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p138_16 : m138.regs.get? .x16 = some (c.a.q.finish.kill.free.live) := by
    simp (disch := decide) only [m138,m137,m136,m135,m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok138 : c.writable (c.frame+176) := (.inl ⟨176,by decide,by decide,by decide,rfl⟩)
  let m139 := storeAdvanced p c.base 138 m138 (c.frame+176) (c.a.q.finish.kill.free.live)
  obtain ⟨h138,l139⟩ := l138.store (j:=139) (ptr:=c.frame) (a:=c.frame+176) (word:=c.a.q.finish.kill.free.live) e
    (.Regidx 16) (.Regidx 2) 176 rfl ok138 (e.writeAligned _ ok138) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p138_2)) (reg16 _ _ ((prepare_read (by decide)).trans p138_16)) rfl
  have r138 : Recorded c (event c.base 138 (some (c.frame+176,8))) m138 m139 := by
    apply h138.recorded
    change event c.base 138 ((m138.regs.get? .x2).map fun a => (a+176#64,8)) = _
    rw [p138_2]; rfl
  have p139_14 : m139.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m139,m138,m137,m136,m135,m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok139 : c.access (c.a.connection+1544) 8 := ⟨rfl,(.inr (.stateWord fit1544))⟩
  have value139 : loadWord p m139 (c.a.connection+1544) = c.a.q.finish.kill.free.cursor := by
    rw [readView]
    simp only [m139,m138,m137,m136,m135,m134,m133,kept_view,store_view e]
    rw [Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+176) (fun y hx hy => e.stackApart y (e.slot _ ⟨176,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy))), Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+104) (fun y hx hy => e.stackApart y (e.slot _ ⟨104,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy))), Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+96) (fun y hx hy => e.stackApart y (e.slot _ ⟨96,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy)))]
    exact val137
  let m140 := advanceRegister c.base 139 m139 .x16 (c.a.q.finish.kill.free.cursor)
  obtain ⟨h139,l140⟩ := l139.load (j:=140) (ptr:=c.a.connection) (a:=c.a.connection+1544) (word:=c.a.q.finish.kill.free.cursor) e
    (.Regidx 14) (.Regidx 16) 1544 .x16 id rfl ok139 (e.readAligned _ _ ok139) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p139_14)) value139 put16 rfl (by decide) rfl
  have r139 : Recorded c (event c.base 139 (some (c.a.connection+1544,8))) m139 m140 := by
    apply h139.recorded
    change event c.base 139 ((m139.regs.get? .x14).map fun a => (a+1544#64,8)) = _
    rw [p139_14]; rfl
  have p140_2 : m140.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m140,m139,m138,m137,m136,m135,m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have p140_16 : m140.regs.get? .x16 = some (c.a.q.finish.kill.free.cursor) := by
    simp (disch := decide) only [m140,m139,m138,m137,m136,m135,m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]
  have ok140 : c.writable (c.frame+184) := (.inl ⟨184,by decide,by decide,by decide,rfl⟩)
  let m141 := storeAdvanced p c.base 140 m140 (c.frame+184) (c.a.q.finish.kill.free.cursor)
  obtain ⟨h140,l141⟩ := l140.store (j:=141) (ptr:=c.frame) (a:=c.frame+184) (word:=c.a.q.finish.kill.free.cursor) e
    (.Regidx 16) (.Regidx 2) 184 rfl ok140 (e.writeAligned _ ok140) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p140_2)) (reg16 _ _ ((prepare_read (by decide)).trans p140_16)) rfl
  have r140 : Recorded c (event c.base 140 (some (c.frame+184,8))) m140 m141 := by
    apply h140.recorded
    change event c.base 140 ((m140.regs.get? .x2).map fun a => (a+184#64,8)) = _
    rw [p140_2]; rfl
  have fr134 : Same c p s m134 := Same.advance h.frame c.base 133 .x16 (word (offset c.a.q))
  have fr135 : Same c p s m135 := store_frame e fr134 ok134
  have fr136 : Same c p s m136 := Same.advance fr135 c.base 135 .x16 ((word (offset c.a.q) + 1520))
  have fr137 : Same c p s m137 := store_frame e fr136 ok136
  have fr138 : Same c p s m138 := Same.advance fr137 c.base 137 .x16 (c.a.q.finish.kill.free.live)
  have fr139 : Same c p s m139 := store_frame e fr138 ok138
  have fr140 : Same c p s m140 := Same.advance fr139 c.base 139 .x16 (c.a.q.finish.kill.free.cursor)
  have fr141 : Same c p s m141 := store_frame e fr140 ok140
  have mem : view p m141 = (((((view p t).write64 (c.frame+96) (word (offset c.a.q))).write64 (c.frame+104) ((word (offset c.a.q) + 1520))).write64 (c.frame+176) (c.a.q.finish.kill.free.live)).write64 (c.frame+184) (c.a.q.finish.kill.free.cursor)) := by
    simp only [m141,m140,m139,m138,m137,m136,m135,m134,m133,kept_view,store_view e]
  have saved : Slots c s (view p m141) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (word (offset c.a.q))) 104 (by decide) (by decide) (by decide) ((word (offset c.a.q) + 1520))) 176 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.live)) 184 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.cursor))
  refine ⟨m141,(r133 (r134 (r135 (r136 (r137 (r138 (r139 (r140 (.done _))))))))),⟨⟨l141.stable,fr141,saved⟩,l141.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m141,m140,m139,m138,m137,m136,m135,m134,m133,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4]


end Libp2p.YamuxFrame.RISCV64
