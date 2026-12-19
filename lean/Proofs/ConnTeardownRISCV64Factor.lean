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
theorem scaleConstant (e : Boundary c p s)
    (h : At c p s t (c.base+480))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (word (alternate c.a.q)))
    (in4 : t.regs.get? .x14 = some (c.a.peer))
    (in6 : t.regs.get? .x16 = some (x)) :
    ∃ u, Segment c.base c.caller t (scaleConstantEvents c) u ∧ At c p s u (c.base+496) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (word (alternate c.a.q)) ∧
      u.regs.get? .x14 = some (c.a.peer) ∧
      u.regs.get? .x15 = some ((7280992178#64)) ∧
      u.regs.get? .x16 = some (x) := by
  let m120 := t
  have l120 : Live c p s m120 120 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex120 := ShellSize.RISCV64.execute_lui (prepared c.base 120 m120) (.Regidx 15) 217 _ (put15 _ _)
  let m121 := advanceRegister c.base 120 m120 .x15 ((888832#64))
  obtain ⟨h120,l121⟩ := l120.writeReg (j:=121) e .x15 ((888832#64)) rfl (by decide) rfl ex120
  have r120 : Recorded c (event c.base 120) m120 m121 := h120.recorded rfl
  have p121_15 : m121.regs.get? .x15 = some ((888832#64)) := by
    simp (disch := decide) only [m121,m120,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]
  have ex121 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 121 m121) _ (.Regidx 15) (.Regidx 15) .ADDI ((888832#64)) 4057
    (reg15 _ _ ((prepare_read (by decide)).trans p121_15)) (put15 _ _)
  let m122 := advanceRegister c.base 121 m121 .x15 ((888793#64))
  obtain ⟨h121,l122⟩ := l121.writeReg (j:=122) e .x15 ((888793#64)) rfl (by decide) rfl ex121
  have r121 : Recorded c (event c.base 121) m121 m122 := h121.recorded rfl
  have p122_15 : m122.regs.get? .x15 = some ((888793#64)) := by
    simp (disch := decide) only [m122,m121,m120,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]
  have ex122 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 122 m122) _ (.Regidx 15) (.Regidx 15) .SLLI ((888793#64)) 13
    (reg15 _ _ ((prepare_read (by decide)).trans p122_15)) (put15 _ _)
  let m123 := advanceRegister c.base 122 m122 .x15 ((7280992256#64))
  obtain ⟨h122,l123⟩ := l122.writeReg (j:=123) e .x15 ((7280992256#64)) rfl (by decide) rfl ex122
  have r122 : Recorded c (event c.base 122) m122 m123 := h122.recorded rfl
  have p123_15 : m123.regs.get? .x15 = some ((7280992256#64)) := by
    simp (disch := decide) only [m123,m122,m121,m120,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]
  have ex123 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 123 m123) _ (.Regidx 15) (.Regidx 15) .ADDI ((7280992256#64)) 4018
    (reg15 _ _ ((prepare_read (by decide)).trans p123_15)) (put15 _ _)
  let m124 := advanceRegister c.base 123 m123 .x15 ((7280992178#64))
  obtain ⟨h123,l124⟩ := l123.writeReg (j:=124) e .x15 ((7280992178#64)) rfl (by decide) rfl ex123
  have r123 : Recorded c (event c.base 123) m123 m124 := h123.recorded rfl
  have fr121 : Same c p s m121 := Same.advance h.frame c.base 120 .x15 ((888832#64))
  have fr122 : Same c p s m122 := Same.advance fr121 c.base 121 .x15 ((888793#64))
  have fr123 : Same c p s m123 := Same.advance fr122 c.base 122 .x15 ((7280992256#64))
  have fr124 : Same c p s m124 := Same.advance fr123 c.base 123 .x15 ((7280992178#64))
  have mem : view p m124 = (view p t) := by
    simp only [m124,m123,m122,m121,m120,kept_view,store_view e]
  have saved : Slots c s (view p m124) := by
    simp only [mem]
    exact h.saved
  refine ⟨m124,(r120 (r121 (r122 (r123 (.done _))))),⟨⟨l124.stable,fr124,saved⟩,l124.pc,?_⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m124,m123,m122,m121,m120,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in6]

theorem scaleIndex (e : Boundary c p s)
    (h : At c p s t (c.base+496))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in3 : t.regs.get? .x13 = some (word (alternate c.a.q)))
    (in4 : t.regs.get? .x14 = some (c.a.peer))
    (in5 : t.regs.get? .x15 = some (7280992178#64))
    (in6 : t.regs.get? .x16 = some (x)) :
    ∃ u, Segment c.base c.caller t (scaleIndexEvents c) u ∧ At c p s u (c.base+508) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x13 = some (word (alternate c.a.q)) ∧
      u.regs.get? .x14 = some (c.a.peer) ∧
      u.regs.get? .x16 = some ((((x * 7280992178#64) <<< 27) >>> 32)) := by
  let m124 := t
  have l124 : Live c p s m124 124 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p124_16 : m124.regs.get? .x16 = some (x) := by
    simp (disch := decide) only [m124,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]
  have p124_15 : m124.regs.get? .x15 = some (7280992178#64) := by
    simp (disch := decide) only [m124,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]
  have ex124 := ShellSize.RISCV64.execute_multiply (prepared c.base 124 m124) (.Regidx 16) (.Regidx 15) (.Regidx 16) _ _ _
    (reg16 _ _ ((prepare_read (by decide)).trans p124_16)) (reg15 _ _ ((prepare_read (by decide)).trans p124_15)) (put16 _ _)
  let m125 := advanceRegister c.base 124 m124 .x16 ((x * 7280992178#64))
  obtain ⟨h124,l125⟩ := l124.writeReg (j:=125) e .x16 ((x * 7280992178#64)) rfl (by decide) rfl ex124
  have r124 : Recorded c (event c.base 124) m124 m125 := h124.recorded rfl
  have p125_16 : m125.regs.get? .x16 = some ((x * 7280992178#64)) := by
    simp (disch := decide) only [m125,m124,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]
  have ex125 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 125 m125) _ (.Regidx 16) (.Regidx 16) .SLLI ((x * 7280992178#64)) 27
    (reg16 _ _ ((prepare_read (by decide)).trans p125_16)) (put16 _ _)
  let m126 := advanceRegister c.base 125 m125 .x16 (((x * 7280992178#64) <<< 27))
  obtain ⟨h125,l126⟩ := l125.writeReg (j:=126) e .x16 (((x * 7280992178#64) <<< 27)) rfl (by decide) rfl ex125
  have r125 : Recorded c (event c.base 125) m125 m126 := h125.recorded rfl
  have p126_16 : m126.regs.get? .x16 = some (((x * 7280992178#64) <<< 27)) := by
    simp (disch := decide) only [m126,m125,m124,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]
  have ex126 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 126 m126) _ (.Regidx 16) (.Regidx 16) .SRLI (((x * 7280992178#64) <<< 27)) 32
    (reg16 _ _ ((prepare_read (by decide)).trans p126_16)) (put16 _ _)
  let m127 := advanceRegister c.base 126 m126 .x16 ((((x * 7280992178#64) <<< 27) >>> 32))
  obtain ⟨h126,l127⟩ := l126.writeReg (j:=127) e .x16 ((((x * 7280992178#64) <<< 27) >>> 32)) rfl (by decide) rfl ex126
  have r126 : Recorded c (event c.base 126) m126 m127 := h126.recorded rfl
  have fr125 : Same c p s m125 := Same.advance h.frame c.base 124 .x16 ((x * 7280992178#64))
  have fr126 : Same c p s m126 := Same.advance fr125 c.base 125 .x16 (((x * 7280992178#64) <<< 27))
  have fr127 : Same c p s m127 := Same.advance fr126 c.base 126 .x16 ((((x * 7280992178#64) <<< 27) >>> 32))
  have mem : view p m127 = (view p t) := by
    simp only [m127,m126,m125,m124,kept_view,store_view e]
  have saved : Slots c s (view p m127) := by
    simp only [mem]
    exact h.saved
  refine ⟨m127,(r124 (r125 (r126 (.done _)))),⟨⟨l127.stable,fr127,saved⟩,l127.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m127,m126,m125,m124,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in3,in4,in5,in6]


end Libp2p.ConnTeardown.RISCV64
