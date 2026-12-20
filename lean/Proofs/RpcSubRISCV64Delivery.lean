import Models.RpcSubRISCV64Events
import Proofs.RpcSubRISCV64Scratch
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem subscription (e : Boundary c p s)
    (h : At c p s t (c.base+472))
    (in4 : t.regs.get? .x14 = some (x))
    (fit120 : c.a.readWord (c.a.input))
    (val119 : (view p t).read64 (c.a.input) = word c.a.q.peer)
    (fit121 : c.a.readWord (c.a.state+1352))
    (val120 : (view p t).read64 (c.a.state+1352) = word c.a.q.entries.length)
    (fit125 : c.a.readWord (c.a.state+1360))
    (val124 : (view p t).read64 (c.a.state+1360) = word c.a.q.subscriptions) :
    ∃ u, Segment c.base c.caller t (subscriptionEvents c) u ∧ At c p s u (c.base+516) ∧
      (view p u) = ((view p t).write64 (c.frame+96) ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (x) ∧
      u.regs.get? .x15 = some ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state)) := by
  let m118 := t
  have l118 : Live c p s m118 118 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p118_2 : m118.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok118 : c.access (c.frame+16) 8 := ⟨rfl,(.inl ⟨16,by decide,by decide,by decide,rfl⟩)⟩
  have value118 : loadWord p m118 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m118,kept_view,store_view e]
    exact h.saved.state
  let m119 := advanceRegister c.base 118 m118 .x10 (c.a.state)
  obtain ⟨h118,l119⟩ := l118.load (j:=119) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 10) 16 .x10 id rfl ok118 (e.readAligned _ _ ok118) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p118_2)) value118 put10 rfl (by decide) rfl
  have r118 : Recorded c (event c.base 118 (some (c.frame+16,8))) m118 m119 := by
    apply h118.recorded
    change event c.base 118 ((m118.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p118_2]; rfl
  have p119_2 : m119.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok119 : c.access (c.frame+24) 8 := ⟨rfl,(.inl ⟨24,by decide,by decide,by decide,rfl⟩)⟩
  have value119 : loadWord p m119 (c.frame+24) = c.a.input := by
    rw [readView]
    simp only [m119,m118,kept_view,store_view e]
    exact h.saved.input
  let m120 := advanceRegister c.base 119 m119 .x11 (c.a.input)
  obtain ⟨h119,l120⟩ := l119.load (j:=120) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.input) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok119 (e.readAligned _ _ ok119) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p119_2)) value119 put11 rfl (by decide) rfl
  have r119 : Recorded c (event c.base 119 (some (c.frame+24,8))) m119 m120 := by
    apply h119.recorded
    change event c.base 119 ((m119.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p119_2]; rfl
  have p120_11 : m120.regs.get? .x11 = some (c.a.input) := by
    simp (disch := decide) only [m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok120 : c.access (c.a.input) 8 := ⟨rfl,(.inr fit120)⟩
  have value120 : loadWord p m120 (c.a.input) = word c.a.q.peer := by
    rw [readView]
    simp only [m120,m119,m118,kept_view,store_view e]
    exact val119
  let m121 := advanceRegister c.base 120 m120 .x15 (word c.a.q.peer)
  obtain ⟨h120,l121⟩ := l120.load (j:=121) (ptr:=c.a.input) (a:=c.a.input) (word:=word c.a.q.peer) e
    (.Regidx 11) (.Regidx 15) 0 .x15 id rfl ok120 (e.readAligned _ _ ok120) (by change c.a.input + 0#64 = _; simp)
    (reg11 _ _ ((prepare_read (by decide)).trans p120_11)) value120 put15 rfl (by decide) rfl
  have r120 : Recorded c (event c.base 120 (some (c.a.input,8))) m120 m121 := by
    apply h120.recorded
    change event c.base 120 ((m120.regs.get? .x11).map fun a => (a+0#64,8)) = _
    rw [p120_11]; simp
  have p121_10 : m121.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok121 : c.access (c.a.state+1352) 8 := ⟨rfl,(.inr fit121)⟩
  have value121 : loadWord p m121 (c.a.state+1352) = word c.a.q.entries.length := by
    rw [readView]
    simp only [m121,m120,m119,m118,kept_view,store_view e]
    exact val120
  let m122 := advanceRegister c.base 121 m121 .x16 (word c.a.q.entries.length)
  obtain ⟨h121,l122⟩ := l121.load (j:=122) (ptr:=c.a.state) (a:=c.a.state+1352) (word:=word c.a.q.entries.length) e
    (.Regidx 10) (.Regidx 16) 1352 .x16 id rfl ok121 (e.readAligned _ _ ok121) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p121_10)) value121 put16 rfl (by decide) rfl
  have r121 : Recorded c (event c.base 121 (some (c.a.state+1352,8))) m121 m122 := by
    apply h121.recorded
    change event c.base 121 ((m121.regs.get? .x10).map fun a => (a+1352#64,8)) = _
    rw [p121_10]; rfl
  have p122_15 : m122.regs.get? .x15 = some (word c.a.q.peer) := by
    simp (disch := decide) only [m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p122_16 : m122.regs.get? .x16 = some (word c.a.q.entries.length) := by
    simp (disch := decide) only [m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex122 := ShellSize.RISCV64.execute_multiply (prepared c.base 122 m122) (.Regidx 15) (.Regidx 16) (.Regidx 15) _ _ _
    (reg15 _ _ ((prepare_read (by decide)).trans p122_15)) (reg16 _ _ ((prepare_read (by decide)).trans p122_16)) (put15 _ _)
  let m123 := advanceRegister c.base 122 m122 .x15 ((word c.a.q.peer * word c.a.q.entries.length))
  obtain ⟨h122,l123⟩ := l122.writeReg (j:=123) e .x15 ((word c.a.q.peer * word c.a.q.entries.length)) rfl (by decide) rfl ex122
  have r122 : Recorded c (event c.base 122) m122 m123 := h122.recorded rfl
  have p123_15 : m123.regs.get? .x15 = some ((word c.a.q.peer * word c.a.q.entries.length)) := by
    simp (disch := decide) only [m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p123_14 : m123.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex123 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 123 m123) _ (.Regidx 15) (.Regidx 14) (.Regidx 15) .ADD ((word c.a.q.peer * word c.a.q.entries.length)) (x)
    (reg15 _ _ ((prepare_read (by decide)).trans p123_15)) (reg14 _ _ ((prepare_read (by decide)).trans p123_14)) (put15 _ _)
  let m124 := advanceRegister c.base 123 m123 .x15 (((word c.a.q.peer * word c.a.q.entries.length) + x))
  obtain ⟨h123,l124⟩ := l123.writeReg (j:=124) e .x15 (((word c.a.q.peer * word c.a.q.entries.length) + x)) rfl (by decide) rfl ex123
  have r123 : Recorded c (event c.base 123) m123 m124 := h123.recorded rfl
  have p124_15 : m124.regs.get? .x15 = some (((word c.a.q.peer * word c.a.q.entries.length) + x)) := by
    simp (disch := decide) only [m124,m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex124 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 124 m124) _ (.Regidx 15) (.Regidx 15) .SLLI (((word c.a.q.peer * word c.a.q.entries.length) + x)) 6
    (reg15 _ _ ((prepare_read (by decide)).trans p124_15)) (put15 _ _)
  let m125 := advanceRegister c.base 124 m124 .x15 ((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6))
  obtain ⟨h124,l125⟩ := l124.writeReg (j:=125) e .x15 ((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6)) rfl (by decide) rfl ex124
  have r124 : Recorded c (event c.base 124) m124 m125 := h124.recorded rfl
  have p125_10 : m125.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m125,m124,m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok125 : c.access (c.a.state+1360) 8 := ⟨rfl,(.inr fit125)⟩
  have value125 : loadWord p m125 (c.a.state+1360) = word c.a.q.subscriptions := by
    rw [readView]
    simp only [m125,m124,m123,m122,m121,m120,m119,m118,kept_view,store_view e]
    exact val124
  let m126 := advanceRegister c.base 125 m125 .x16 (word c.a.q.subscriptions)
  obtain ⟨h125,l126⟩ := l125.load (j:=126) (ptr:=c.a.state) (a:=c.a.state+1360) (word:=word c.a.q.subscriptions) e
    (.Regidx 10) (.Regidx 16) 1360 .x16 id rfl ok125 (e.readAligned _ _ ok125) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p125_10)) value125 put16 rfl (by decide) rfl
  have r125 : Recorded c (event c.base 125 (some (c.a.state+1360,8))) m125 m126 := by
    apply h125.recorded
    change event c.base 125 ((m125.regs.get? .x10).map fun a => (a+1360#64,8)) = _
    rw [p125_10]; rfl
  have p126_15 : m126.regs.get? .x15 = some ((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6)) := by
    simp (disch := decide) only [m126,m125,m124,m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p126_16 : m126.regs.get? .x16 = some (word c.a.q.subscriptions) := by
    simp (disch := decide) only [m126,m125,m124,m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex126 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 126 m126) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .ADD ((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6)) (word c.a.q.subscriptions)
    (reg15 _ _ ((prepare_read (by decide)).trans p126_15)) (reg16 _ _ ((prepare_read (by decide)).trans p126_16)) (put15 _ _)
  let m127 := advanceRegister c.base 126 m126 .x15 (((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions))
  obtain ⟨h126,l127⟩ := l126.writeReg (j:=127) e .x15 (((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions)) rfl (by decide) rfl ex126
  have r126 : Recorded c (event c.base 126) m126 m127 := h126.recorded rfl
  have p127_15 : m127.regs.get? .x15 = some (((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions)) := by
    simp (disch := decide) only [m127,m126,m125,m124,m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p127_10 : m127.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m127,m126,m125,m124,m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ex127 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 127 m127) _ (.Regidx 15) (.Regidx 10) (.Regidx 15) .ADD (((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions)) (c.a.state)
    (reg15 _ _ ((prepare_read (by decide)).trans p127_15)) (reg10 _ _ ((prepare_read (by decide)).trans p127_10)) (put15 _ _)
  let m128 := advanceRegister c.base 127 m127 .x15 ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state))
  obtain ⟨h127,l128⟩ := l127.writeReg (j:=128) e .x15 ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state)) rfl (by decide) rfl ex127
  have r127 : Recorded c (event c.base 127) m127 m128 := h127.recorded rfl
  have p128_2 : m128.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have p128_15 : m128.regs.get? .x15 = some ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state)) := by
    simp (disch := decide) only [m128,m127,m126,m125,m124,m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]
  have ok128 : c.writable (c.frame+96) := (.inl ⟨96,by decide,by decide,by decide,rfl⟩)
  let m129 := storeAdvanced p c.base 128 m128 (c.frame+96) ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state))
  obtain ⟨h128,l129⟩ := l128.store (j:=129) (ptr:=c.frame) (a:=c.frame+96) (word:=(((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state)) e
    (.Regidx 15) (.Regidx 2) 96 rfl ok128 (e.writeAligned _ ok128) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p128_2)) (reg15 _ _ ((prepare_read (by decide)).trans p128_15)) rfl
  have r128 : Recorded c (event c.base 128 (some (c.frame+96,8))) m128 m129 := by
    apply h128.recorded
    change event c.base 128 ((m128.regs.get? .x2).map fun a => (a+96#64,8)) = _
    rw [p128_2]; rfl
  have fr119 : Same c p s m119 := Same.advance h.frame c.base 118 .x10 (c.a.state)
  have fr120 : Same c p s m120 := Same.advance fr119 c.base 119 .x11 (c.a.input)
  have fr121 : Same c p s m121 := Same.advance fr120 c.base 120 .x15 (word c.a.q.peer)
  have fr122 : Same c p s m122 := Same.advance fr121 c.base 121 .x16 (word c.a.q.entries.length)
  have fr123 : Same c p s m123 := Same.advance fr122 c.base 122 .x15 ((word c.a.q.peer * word c.a.q.entries.length))
  have fr124 : Same c p s m124 := Same.advance fr123 c.base 123 .x15 (((word c.a.q.peer * word c.a.q.entries.length) + x))
  have fr125 : Same c p s m125 := Same.advance fr124 c.base 124 .x15 ((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6))
  have fr126 : Same c p s m126 := Same.advance fr125 c.base 125 .x16 (word c.a.q.subscriptions)
  have fr127 : Same c p s m127 := Same.advance fr126 c.base 126 .x15 (((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions))
  have fr128 : Same c p s m128 := Same.advance fr127 c.base 127 .x15 ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state))
  have fr129 : Same c p s m129 := store_frame e fr128 ok128
  have mem : view p m129 = ((view p t).write64 (c.frame+96) ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state))) := by
    simp only [m129,m128,m127,m126,m125,m124,m123,m122,m121,m120,m119,m118,kept_view,store_view e]
  have saved : Slots c s (view p m129) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) ((((((word c.a.q.peer * word c.a.q.entries.length) + x) <<< 6) + word c.a.q.subscriptions) + c.a.state)))
  refine ⟨m129,(r118 (r119 (r120 (r121 (r122 (r123 (r124 (r125 (r126 (r127 (r128 (.done _)))))))))))),⟨⟨l129.stable,fr129,saved⟩,l129.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m129,m128,m127,m126,m125,m124,m123,m122,m121,m120,m119,m118,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in4]


theorem topicRow (e : Boundary c p s)
    (h : At c p s t (c.base+516))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in4 : t.regs.get? .x14 = some (x))
    (in5 : t.regs.get? .x15 = some (y))
    (fit131 : c.a.readWord (c.a.state+1344))
    (val130 : (view p t).read64 (c.a.state+1344) = word c.a.q.table) :
    ∃ u, Segment c.base c.caller t (topicRowEvents c) u ∧ At c p s u (c.base+540) ∧
      (view p u) = ((view p t).write64 (c.frame+104) ((((x * (456#64)) + word c.a.q.table) + c.a.state))) ∧
      u.regs.get? .x15 = some (y) := by
  let m129 := t
  have l129 : Live c p s m129 129 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex129 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 129 m129) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 456
    rfl (put17 _ _)
  let m130 := advanceRegister c.base 129 m129 .x17 ((456#64))
  obtain ⟨h129,l130⟩ := l129.writeReg (j:=130) e .x17 ((456#64)) rfl (by decide) rfl ex129
  have r129 : Recorded c (event c.base 129) m129 m130 := h129.recorded rfl
  have p130_14 : m130.regs.get? .x14 = some (x) := by
    simp (disch := decide) only [m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have p130_17 : m130.regs.get? .x17 = some ((456#64)) := by
    simp (disch := decide) only [m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have ex130 := ShellSize.RISCV64.execute_multiply (prepared c.base 130 m130) (.Regidx 14) (.Regidx 17) (.Regidx 14) _ _ _
    (reg14 _ _ ((prepare_read (by decide)).trans p130_14)) (reg17 _ _ ((prepare_read (by decide)).trans p130_17)) (put14 _ _)
  let m131 := advanceRegister c.base 130 m130 .x14 ((x * (456#64)))
  obtain ⟨h130,l131⟩ := l130.writeReg (j:=131) e .x14 ((x * (456#64))) rfl (by decide) rfl ex130
  have r130 : Recorded c (event c.base 130) m130 m131 := h130.recorded rfl
  have p131_10 : m131.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have ok131 : c.access (c.a.state+1344) 8 := ⟨rfl,(.inr fit131)⟩
  have value131 : loadWord p m131 (c.a.state+1344) = word c.a.q.table := by
    rw [readView]
    simp only [m131,m130,m129,kept_view,store_view e]
    exact val130
  let m132 := advanceRegister c.base 131 m131 .x16 (word c.a.q.table)
  obtain ⟨h131,l132⟩ := l131.load (j:=132) (ptr:=c.a.state) (a:=c.a.state+1344) (word:=word c.a.q.table) e
    (.Regidx 10) (.Regidx 16) 1344 .x16 id rfl ok131 (e.readAligned _ _ ok131) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans p131_10)) value131 put16 rfl (by decide) rfl
  have r131 : Recorded c (event c.base 131 (some (c.a.state+1344,8))) m131 m132 := by
    apply h131.recorded
    change event c.base 131 ((m131.regs.get? .x10).map fun a => (a+1344#64,8)) = _
    rw [p131_10]; rfl
  have p132_14 : m132.regs.get? .x14 = some ((x * (456#64))) := by
    simp (disch := decide) only [m132,m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have p132_16 : m132.regs.get? .x16 = some (word c.a.q.table) := by
    simp (disch := decide) only [m132,m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have ex132 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 132 m132) _ (.Regidx 14) (.Regidx 16) (.Regidx 14) .ADD ((x * (456#64))) (word c.a.q.table)
    (reg14 _ _ ((prepare_read (by decide)).trans p132_14)) (reg16 _ _ ((prepare_read (by decide)).trans p132_16)) (put14 _ _)
  let m133 := advanceRegister c.base 132 m132 .x14 (((x * (456#64)) + word c.a.q.table))
  obtain ⟨h132,l133⟩ := l132.writeReg (j:=133) e .x14 (((x * (456#64)) + word c.a.q.table)) rfl (by decide) rfl ex132
  have r132 : Recorded c (event c.base 132) m132 m133 := h132.recorded rfl
  have p133_14 : m133.regs.get? .x14 = some (((x * (456#64)) + word c.a.q.table)) := by
    simp (disch := decide) only [m133,m132,m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have p133_10 : m133.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [m133,m132,m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have ex133 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 133 m133) _ (.Regidx 14) (.Regidx 10) (.Regidx 14) .ADD (((x * (456#64)) + word c.a.q.table)) (c.a.state)
    (reg14 _ _ ((prepare_read (by decide)).trans p133_14)) (reg10 _ _ ((prepare_read (by decide)).trans p133_10)) (put14 _ _)
  let m134 := advanceRegister c.base 133 m133 .x14 ((((x * (456#64)) + word c.a.q.table) + c.a.state))
  obtain ⟨h133,l134⟩ := l133.writeReg (j:=134) e .x14 ((((x * (456#64)) + word c.a.q.table) + c.a.state)) rfl (by decide) rfl ex133
  have r133 : Recorded c (event c.base 133) m133 m134 := h133.recorded rfl
  have p134_2 : m134.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m134,m133,m132,m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have p134_14 : m134.regs.get? .x14 = some ((((x * (456#64)) + word c.a.q.table) + c.a.state)) := by
    simp (disch := decide) only [m134,m133,m132,m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]
  have ok134 : c.writable (c.frame+104) := (.inl ⟨104,by decide,by decide,by decide,rfl⟩)
  let m135 := storeAdvanced p c.base 134 m134 (c.frame+104) ((((x * (456#64)) + word c.a.q.table) + c.a.state))
  obtain ⟨h134,l135⟩ := l134.store (j:=135) (ptr:=c.frame) (a:=c.frame+104) (word:=(((x * (456#64)) + word c.a.q.table) + c.a.state)) e
    (.Regidx 14) (.Regidx 2) 104 rfl ok134 (e.writeAligned _ ok134) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p134_2)) (reg14 _ _ ((prepare_read (by decide)).trans p134_14)) rfl
  have r134 : Recorded c (event c.base 134 (some (c.frame+104,8))) m134 m135 := by
    apply h134.recorded
    change event c.base 134 ((m134.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p134_2]; rfl
  have fr130 : Same c p s m130 := Same.advance h.frame c.base 129 .x17 ((456#64))
  have fr131 : Same c p s m131 := Same.advance fr130 c.base 130 .x14 ((x * (456#64)))
  have fr132 : Same c p s m132 := Same.advance fr131 c.base 131 .x16 (word c.a.q.table)
  have fr133 : Same c p s m133 := Same.advance fr132 c.base 132 .x14 (((x * (456#64)) + word c.a.q.table))
  have fr134 : Same c p s m134 := Same.advance fr133 c.base 133 .x14 ((((x * (456#64)) + word c.a.q.table) + c.a.state))
  have fr135 : Same c p s m135 := store_frame e fr134 ok134
  have mem : view p m135 = ((view p t).write64 (c.frame+104) ((((x * (456#64)) + word c.a.q.table) + c.a.state))) := by
    simp only [m135,m134,m133,m132,m131,m130,m129,kept_view,store_view e]
  have saved : Slots c s (view p m135) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) ((((x * (456#64)) + word c.a.q.table) + c.a.state)))
  refine ⟨m135,(r129 (r130 (r131 (r132 (r133 (r134 (.done _))))))),⟨⟨l135.stable,fr135,saved⟩,l135.pc,?_⟩,mem,?_⟩
  all_goals simp (disch := decide) only [m135,m134,m133,m132,m131,m130,m129,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4,in5]


theorem subscribed (e : Boundary c p s) (ix : Nat)
    (h : At c p s t (c.base+540))
    (in5 : t.regs.get? .x15 = some ((c.a.sub ix)))
    (fit135 : c.a.readWord ((c.a.sub ix)))
    (val134 : (view p t).read64 ((c.a.sub ix)) = member c.a.q ix)
    (val136 : (view p t).read64 (c.frame+72) = x) :
    ∃ u, Segment c.base c.caller t (subscribedEvents c ix) u ∧ At c p s u (c.base+552) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x16 = some ((member c.a.q ix &&& 1)) ∧
      u.regs.get? .x17 = some (x) := by
  let m135 := t
  have l135 : Live c p s m135 135 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p135_15 : m135.regs.get? .x15 = some ((c.a.sub ix)) := by
    simp (disch := decide) only [m135,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ok135 : c.access ((c.a.sub ix)) 8 := ⟨rfl,(.inr fit135)⟩
  have value135 : loadWord p m135 ((c.a.sub ix)) = member c.a.q ix := by
    rw [readView]
    simp only [m135,kept_view,store_view e]
    exact val134
  let m136 := advanceRegister c.base 135 m135 .x16 (member c.a.q ix)
  obtain ⟨h135,l136⟩ := l135.load (j:=136) (ptr:=(c.a.sub ix)) (a:=(c.a.sub ix)) (word:=member c.a.q ix) e
    (.Regidx 15) (.Regidx 16) 0 .x16 id rfl ok135 (e.readAligned _ _ ok135) (by change (c.a.sub ix) + 0#64 = _; simp)
    (reg15 _ _ ((prepare_read (by decide)).trans p135_15)) value135 put16 rfl (by decide) rfl
  have r135 : Recorded c (event c.base 135 (some ((c.a.sub ix),8))) m135 m136 := by
    apply h135.recorded
    change event c.base 135 ((m135.regs.get? .x15).map fun a => (a+0#64,8)) = _
    rw [p135_15]; simp
  have p136_16 : m136.regs.get? .x16 = some (member c.a.q ix) := by
    simp (disch := decide) only [m136,m135,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ex136 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 136 m136) _ (.Regidx 16) (.Regidx 16) .ANDI (member c.a.q ix) 1
    (reg16 _ _ ((prepare_read (by decide)).trans p136_16)) (put16 _ _)
  let m137 := advanceRegister c.base 136 m136 .x16 ((member c.a.q ix &&& 1))
  obtain ⟨h136,l137⟩ := l136.writeReg (j:=137) e .x16 ((member c.a.q ix &&& 1)) rfl (by decide) rfl ex136
  have r136 : Recorded c (event c.base 136) m136 m137 := h136.recorded rfl
  have p137_2 : m137.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m137,m136,m135,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]
  have ok137 : c.access (c.frame+72) 8 := ⟨rfl,(.inl ⟨72,by decide,by decide,by decide,rfl⟩)⟩
  have value137 : loadWord p m137 (c.frame+72) = x := by
    rw [readView]
    simp only [m137,m136,m135,kept_view,store_view e]
    exact val136
  let m138 := advanceRegister c.base 137 m137 .x17 (x)
  obtain ⟨h137,l138⟩ := l137.load (j:=138) (ptr:=c.frame) (a:=c.frame+72) (word:=x) e
    (.Regidx 2) (.Regidx 17) 72 .x17 id rfl ok137 (e.readAligned _ _ ok137) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p137_2)) value137 put17 rfl (by decide) rfl
  have r137 : Recorded c (event c.base 137 (some (c.frame+72,8))) m137 m138 := by
    apply h137.recorded
    change event c.base 137 ((m137.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p137_2]; rfl
  have fr136 : Same c p s m136 := Same.advance h.frame c.base 135 .x16 (member c.a.q ix)
  have fr137 : Same c p s m137 := Same.advance fr136 c.base 136 .x16 ((member c.a.q ix &&& 1))
  have fr138 : Same c p s m138 := Same.advance fr137 c.base 137 .x17 (x)
  have mem : view p m138 = (view p t) := by
    simp only [m138,m137,m136,m135,kept_view,store_view e]
  have saved : Slots c s (view p m138) := by
    simp only [mem]
    exact h.saved
  refine ⟨m138,(r135 (r136 (r137 (.done _)))),⟨⟨l138.stable,fr138,saved⟩,l138.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m138,m137,m136,m135,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in5]


theorem notifyArgs (e : Boundary c p s)
    (h : At c p s t (c.base+564))
    (in7 : t.regs.get? .x17 = some (x)) :
    ∃ u, Segment c.base c.caller t (notifyArgsEvents c) u ∧ At c p s u (c.base+580) ∧
      (view p u) = ((view p t).write64 (c.frame+56) (x)) ∧
      u.regs.get? .x10 = some (c.a.actions) ∧
      u.regs.get? .x11 = some (c.frame+176) ∧
      u.regs.get? .x12 = some (c.frame+48) := by
  let m141 := t
  have l141 : Live c p s m141 141 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p141_2 : m141.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]
  have p141_17 : m141.regs.get? .x17 = some (x) := by
    simp (disch := decide) only [m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]
  have ok141 : c.writable (c.frame+56) := (.inl ⟨56,by decide,by decide,by decide,rfl⟩)
  let m142 := storeAdvanced p c.base 141 m141 (c.frame+56) (x)
  obtain ⟨h141,l142⟩ := l141.store (j:=142) (ptr:=c.frame) (a:=c.frame+56) (word:=x) e
    (.Regidx 17) (.Regidx 2) 56 rfl ok141 (e.writeAligned _ ok141) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p141_2)) (reg17 _ _ ((prepare_read (by decide)).trans p141_17)) rfl
  have r141 : Recorded c (event c.base 141 (some (c.frame+56,8))) m141 m142 := by
    apply h141.recorded
    change event c.base 141 ((m141.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p141_2]; rfl
  have p142_2 : m142.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]
  have ok142 : c.access (c.frame+32) 8 := ⟨rfl,(.inl ⟨32,by decide,by decide,by decide,rfl⟩)⟩
  have value142 : loadWord p m142 (c.frame+32) = c.a.actions := by
    rw [readView]
    simp only [m142,m141,kept_view,store_view e]
    rw [savedWord e _ (c.frame+56) (c.frame+32) _ ⟨56,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.actions
  let m143 := advanceRegister c.base 142 m142 .x10 (c.a.actions)
  obtain ⟨h142,l143⟩ := l142.load (j:=143) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 10) 32 .x10 id rfl ok142 (e.readAligned _ _ ok142) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p142_2)) value142 put10 rfl (by decide) rfl
  have r142 : Recorded c (event c.base 142 (some (c.frame+32,8))) m142 m143 := by
    apply h142.recorded
    change event c.base 142 ((m142.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p142_2]; rfl
  have p143_2 : m143.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]
  have ex143 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 143 m143) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 176
    (read_x2 _ _ ((prepare_read (by decide)).trans p143_2)) (put11 _ _)
  let m144 := advanceRegister c.base 143 m143 .x11 (c.frame+176)
  obtain ⟨h143,l144⟩ := l143.writeReg (j:=144) e .x11 (c.frame+176) rfl (by decide) rfl ex143
  have r143 : Recorded c (event c.base 143) m143 m144 := h143.recorded rfl
  have p144_2 : m144.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]
  have ex144 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 144 m144) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 48
    (read_x2 _ _ ((prepare_read (by decide)).trans p144_2)) (put12 _ _)
  let m145 := advanceRegister c.base 144 m144 .x12 (c.frame+48)
  obtain ⟨h144,l145⟩ := l144.writeReg (j:=145) e .x12 (c.frame+48) rfl (by decide) rfl ex144
  have r144 : Recorded c (event c.base 144) m144 m145 := h144.recorded rfl
  have fr142 : Same c p s m142 := store_frame e h.frame ok141
  have fr143 : Same c p s m143 := Same.advance fr142 c.base 142 .x10 (c.a.actions)
  have fr144 : Same c p s m144 := Same.advance fr143 c.base 143 .x11 (c.frame+176)
  have fr145 : Same c p s m145 := Same.advance fr144 c.base 144 .x12 (c.frame+48)
  have mem : view p m145 = ((view p t).write64 (c.frame+56) (x)) := by
    simp only [m145,m144,m143,m142,m141,kept_view,store_view e]
  have saved : Slots c s (view p m145) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 56 (by decide) (by decide) (by decide) (x))
  refine ⟨m145,(r141 (r142 (r143 (r144 (.done _))))),⟨⟨l145.stable,fr145,saved⟩,l145.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m145,m144,m143,m142,m141,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in7]


end Libp2p.RpcSub.RISCV64
