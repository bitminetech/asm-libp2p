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

theorem sizeBytes (e : Boundary c p s)
    (h : At c p s t (c.base+176))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in4 : t.regs.get? .x14 = some (c.a.connection))
    (fit1440 : ∀ y, covers (c.a.connection+1440) 8 y → covers c.a.state c.a.extent y)
    (val42 : (view p t).read64 (c.a.connection+1440) = c.a.q.second)
    (val61 : (view p t).read64 (c.frame+104) = kind c.a.q) :
    ∃ u, Segment c.base c.caller t (sizeBytesEvents c) u ∧ At c p s u (c.base+256) ∧
      (view p u) = ((view p t).write64 (c.frame+40) ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255)))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x14 = some (c.a.connection) ∧
      u.regs.get? .x15 = some ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255))) ∧
      u.regs.get? .x16 = some (kind c.a.q) := by
  let m44 := t
  have l44 : Live c p s m44 44 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p44_14 : m44.regs.get? .x14 = some (c.a.connection) := by
    simp (disch := decide) only [m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ok44 : c.access (c.a.connection+1440) 8 := ⟨rfl,(.inr (.stateWord fit1440))⟩
  have value44 : loadWord p m44 (c.a.connection+1440) = c.a.q.second := by
    rw [readView]
    simp only [m44,kept_view,store_view e]
    exact val42
  let m45 := advanceRegister c.base 44 m44 .x17 (c.a.q.second)
  obtain ⟨h44,l45⟩ := l44.load (j:=45) (ptr:=c.a.connection) (a:=c.a.connection+1440) (word:=c.a.q.second) e
    (.Regidx 14) (.Regidx 17) 1440 .x17 id rfl ok44 (e.readAligned _ _ ok44) rfl
    (reg14 _ _ ((prepare_read (by decide)).trans p44_14)) value44 put17 rfl (by decide) rfl
  have r44 : Recorded c (event c.base 44 (some (c.a.connection+1440,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x14).map fun a => (a+1440#64,8)) = _
    rw [p44_14]; rfl
  have p45_17 : m45.regs.get? .x17 = some (c.a.q.second) := by
    simp (disch := decide) only [m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex45 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 45 m45) _ (.Regidx 17) (.Regidx 15) .ADDI (c.a.q.second) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p45_17)) (put15 _ _)
  have same45 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.second) 0 = c.a.q.second := by
    change c.a.q.second + 0#64 = _
    simp
  rw [same45] at ex45
  let m46 := advanceRegister c.base 45 m45 .x15 (c.a.q.second)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x15 (c.a.q.second) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have p46_15 : m46.regs.get? .x15 = some (c.a.q.second) := by
    simp (disch := decide) only [m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex46 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 46 m46) _ (.Regidx 15) (.Regidx 15) .ANDI (c.a.q.second) 255
    (reg15 _ _ ((prepare_read (by decide)).trans p46_15)) (put15 _ _)
  let m47 := advanceRegister c.base 46 m46 .x15 ((c.a.q.second &&& 255))
  obtain ⟨h46,l47⟩ := l46.writeReg (j:=47) e .x15 ((c.a.q.second &&& 255)) rfl (by decide) rfl ex46
  have r46 : Recorded c (event c.base 46) m46 m47 := h46.recorded rfl
  have p47_15 : m47.regs.get? .x15 = some ((c.a.q.second &&& 255)) := by
    simp (disch := decide) only [m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex47 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 47 m47) _ (.Regidx 15) (.Regidx 15) .SLLI ((c.a.q.second &&& 255)) 8
    (reg15 _ _ ((prepare_read (by decide)).trans p47_15)) (put15 _ _)
  let m48 := advanceRegister c.base 47 m47 .x15 (((c.a.q.second &&& 255) <<< 8))
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x15 (((c.a.q.second &&& 255) <<< 8)) rfl (by decide) rfl ex47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  have p48_17 : m48.regs.get? .x17 = some (c.a.q.second) := by
    simp (disch := decide) only [m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex48 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 48 m48) _ (.Regidx 17) (.Regidx 16) .ADDI (c.a.q.second) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p48_17)) (put16 _ _)
  have same48 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.second) 0 = c.a.q.second := by
    change c.a.q.second + 0#64 = _
    simp
  rw [same48] at ex48
  let m49 := advanceRegister c.base 48 m48 .x16 (c.a.q.second)
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x16 (c.a.q.second) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have p49_16 : m49.regs.get? .x16 = some (c.a.q.second) := by
    simp (disch := decide) only [m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex49 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 49 m49) _ (.Regidx 16) (.Regidx 16) .SRLI (c.a.q.second) 8
    (reg16 _ _ ((prepare_read (by decide)).trans p49_16)) (put16 _ _)
  let m50 := advanceRegister c.base 49 m49 .x16 ((c.a.q.second >>> 8))
  obtain ⟨h49,l50⟩ := l49.writeReg (j:=50) e .x16 ((c.a.q.second >>> 8)) rfl (by decide) rfl ex49
  have r49 : Recorded c (event c.base 49) m49 m50 := h49.recorded rfl
  have p50_16 : m50.regs.get? .x16 = some ((c.a.q.second >>> 8)) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex50 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 50 m50) _ (.Regidx 16) (.Regidx 16) .ANDI ((c.a.q.second >>> 8)) 255
    (reg16 _ _ ((prepare_read (by decide)).trans p50_16)) (put16 _ _)
  let m51 := advanceRegister c.base 50 m50 .x16 (((c.a.q.second >>> 8) &&& 255))
  obtain ⟨h50,l51⟩ := l50.writeReg (j:=51) e .x16 (((c.a.q.second >>> 8) &&& 255)) rfl (by decide) rfl ex50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have p51_15 : m51.regs.get? .x15 = some (((c.a.q.second &&& 255) <<< 8)) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have p51_16 : m51.regs.get? .x16 = some (((c.a.q.second >>> 8) &&& 255)) := by
    simp (disch := decide) only [m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex51 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 51 m51) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .OR (((c.a.q.second &&& 255) <<< 8)) (((c.a.q.second >>> 8) &&& 255))
    (reg15 _ _ ((prepare_read (by decide)).trans p51_15)) (reg16 _ _ ((prepare_read (by decide)).trans p51_16)) (put15 _ _)
  let m52 := advanceRegister c.base 51 m51 .x15 ((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)))
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x15 ((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255))) rfl (by decide) rfl ex51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have p52_15 : m52.regs.get? .x15 = some ((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255))) := by
    simp (disch := decide) only [m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex52 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 52 m52) _ (.Regidx 15) (.Regidx 15) .SLLI ((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255))) 8
    (reg15 _ _ ((prepare_read (by decide)).trans p52_15)) (put15 _ _)
  let m53 := advanceRegister c.base 52 m52 .x15 (((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8))
  obtain ⟨h52,l53⟩ := l52.writeReg (j:=53) e .x15 (((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8)) rfl (by decide) rfl ex52
  have r52 : Recorded c (event c.base 52) m52 m53 := h52.recorded rfl
  have p53_17 : m53.regs.get? .x17 = some (c.a.q.second) := by
    simp (disch := decide) only [m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex53 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 53 m53) _ (.Regidx 17) (.Regidx 16) .ADDI (c.a.q.second) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p53_17)) (put16 _ _)
  have same53 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.second) 0 = c.a.q.second := by
    change c.a.q.second + 0#64 = _
    simp
  rw [same53] at ex53
  let m54 := advanceRegister c.base 53 m53 .x16 (c.a.q.second)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x16 (c.a.q.second) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have p54_16 : m54.regs.get? .x16 = some (c.a.q.second) := by
    simp (disch := decide) only [m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex54 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 54 m54) _ (.Regidx 16) (.Regidx 16) .SRLI (c.a.q.second) 16
    (reg16 _ _ ((prepare_read (by decide)).trans p54_16)) (put16 _ _)
  let m55 := advanceRegister c.base 54 m54 .x16 ((c.a.q.second >>> 16))
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x16 ((c.a.q.second >>> 16)) rfl (by decide) rfl ex54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl
  have p55_16 : m55.regs.get? .x16 = some ((c.a.q.second >>> 16)) := by
    simp (disch := decide) only [m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex55 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 55 m55) _ (.Regidx 16) (.Regidx 16) .ANDI ((c.a.q.second >>> 16)) 255
    (reg16 _ _ ((prepare_read (by decide)).trans p55_16)) (put16 _ _)
  let m56 := advanceRegister c.base 55 m55 .x16 (((c.a.q.second >>> 16) &&& 255))
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x16 (((c.a.q.second >>> 16) &&& 255)) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  have p56_15 : m56.regs.get? .x15 = some (((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8)) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have p56_16 : m56.regs.get? .x16 = some (((c.a.q.second >>> 16) &&& 255)) := by
    simp (disch := decide) only [m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex56 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 56 m56) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .OR (((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8)) (((c.a.q.second >>> 16) &&& 255))
    (reg15 _ _ ((prepare_read (by decide)).trans p56_15)) (reg16 _ _ ((prepare_read (by decide)).trans p56_16)) (put15 _ _)
  let m57 := advanceRegister c.base 56 m56 .x15 ((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)))
  obtain ⟨h56,l57⟩ := l56.writeReg (j:=57) e .x15 ((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255))) rfl (by decide) rfl ex56
  have r56 : Recorded c (event c.base 56) m56 m57 := h56.recorded rfl
  have p57_15 : m57.regs.get? .x15 = some ((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255))) := by
    simp (disch := decide) only [m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex57 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 57 m57) _ (.Regidx 15) (.Regidx 15) .SLLI ((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255))) 8
    (reg15 _ _ ((prepare_read (by decide)).trans p57_15)) (put15 _ _)
  let m58 := advanceRegister c.base 57 m57 .x15 (((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8))
  obtain ⟨h57,l58⟩ := l57.writeReg (j:=58) e .x15 (((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8)) rfl (by decide) rfl ex57
  have r57 : Recorded c (event c.base 57) m57 m58 := h57.recorded rfl
  have p58_17 : m58.regs.get? .x17 = some (c.a.q.second) := by
    simp (disch := decide) only [m58,m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex58 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 58 m58) _ (.Regidx 17) (.Regidx 16) .ADDI (c.a.q.second) 0
    (reg17 _ _ ((prepare_read (by decide)).trans p58_17)) (put16 _ _)
  have same58 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.a.q.second) 0 = c.a.q.second := by
    change c.a.q.second + 0#64 = _
    simp
  rw [same58] at ex58
  let m59 := advanceRegister c.base 58 m58 .x16 (c.a.q.second)
  obtain ⟨h58,l59⟩ := l58.writeReg (j:=59) e .x16 (c.a.q.second) rfl (by decide) rfl ex58
  have r58 : Recorded c (event c.base 58) m58 m59 := h58.recorded rfl
  have p59_16 : m59.regs.get? .x16 = some (c.a.q.second) := by
    simp (disch := decide) only [m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex59 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 59 m59) _ (.Regidx 16) (.Regidx 16) .SRLI (c.a.q.second) 24
    (reg16 _ _ ((prepare_read (by decide)).trans p59_16)) (put16 _ _)
  let m60 := advanceRegister c.base 59 m59 .x16 ((c.a.q.second >>> 24))
  obtain ⟨h59,l60⟩ := l59.writeReg (j:=60) e .x16 ((c.a.q.second >>> 24)) rfl (by decide) rfl ex59
  have r59 : Recorded c (event c.base 59) m59 m60 := h59.recorded rfl
  have p60_16 : m60.regs.get? .x16 = some ((c.a.q.second >>> 24)) := by
    simp (disch := decide) only [m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex60 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 60 m60) _ (.Regidx 16) (.Regidx 16) .ANDI ((c.a.q.second >>> 24)) 255
    (reg16 _ _ ((prepare_read (by decide)).trans p60_16)) (put16 _ _)
  let m61 := advanceRegister c.base 60 m60 .x16 (((c.a.q.second >>> 24) &&& 255))
  obtain ⟨h60,l61⟩ := l60.writeReg (j:=61) e .x16 (((c.a.q.second >>> 24) &&& 255)) rfl (by decide) rfl ex60
  have r60 : Recorded c (event c.base 60) m60 m61 := h60.recorded rfl
  have p61_15 : m61.regs.get? .x15 = some (((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8)) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have p61_16 : m61.regs.get? .x16 = some (((c.a.q.second >>> 24) &&& 255)) := by
    simp (disch := decide) only [m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ex61 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 61 m61) _ (.Regidx 15) (.Regidx 16) (.Regidx 15) .OR (((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8)) (((c.a.q.second >>> 24) &&& 255))
    (reg15 _ _ ((prepare_read (by decide)).trans p61_15)) (reg16 _ _ ((prepare_read (by decide)).trans p61_16)) (put15 _ _)
  let m62 := advanceRegister c.base 61 m61 .x15 ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255)))
  obtain ⟨h61,l62⟩ := l61.writeReg (j:=62) e .x15 ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255))) rfl (by decide) rfl ex61
  have r61 : Recorded c (event c.base 61) m61 m62 := h61.recorded rfl
  have p62_2 : m62.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have p62_15 : m62.regs.get? .x15 = some ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255))) := by
    simp (disch := decide) only [m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ok62 : c.writable (c.frame+40) := (.inl ⟨40,by decide,by decide,by decide,rfl⟩)
  let m63 := storeAdvanced p c.base 62 m62 (c.frame+40) ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255)))
  obtain ⟨h62,l63⟩ := l62.store (j:=63) (ptr:=c.frame) (a:=c.frame+40) (word:=(((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255))) e
    (.Regidx 15) (.Regidx 2) 40 rfl ok62 (e.writeAligned _ ok62) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p62_2)) (reg15 _ _ ((prepare_read (by decide)).trans p62_15)) rfl
  have r62 : Recorded c (event c.base 62 (some (c.frame+40,8))) m62 m63 := by
    apply h62.recorded
    change event c.base 62 ((m62.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p62_2]; rfl
  have p63_2 : m63.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]
  have ok63 : c.access (c.frame+104) 8 := ⟨rfl,(.inl ⟨104,by decide,by decide,by decide,rfl⟩)⟩
  have value63 : loadWord p m63 (c.frame+104) = kind c.a.q := by
    rw [readView]
    simp only [m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,kept_view,store_view e]
    rw [savedWord e _ (c.frame+40) (c.frame+104) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨104,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val61
  let m64 := advanceRegister c.base 63 m63 .x16 (kind c.a.q)
  obtain ⟨h63,l64⟩ := l63.load (j:=64) (ptr:=c.frame) (a:=c.frame+104) (word:=kind c.a.q) e
    (.Regidx 2) (.Regidx 16) 104 .x16 id rfl ok63 (e.readAligned _ _ ok63) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p63_2)) value63 put16 rfl (by decide) rfl
  have r63 : Recorded c (event c.base 63 (some (c.frame+104,8))) m63 m64 := by
    apply h63.recorded
    change event c.base 63 ((m63.regs.get? .x2).map fun a => (a+104#64,8)) = _
    rw [p63_2]; rfl
  have fr45 : Same c p s m45 := Same.advance h.frame c.base 44 .x17 (c.a.q.second)
  have fr46 : Same c p s m46 := Same.advance fr45 c.base 45 .x15 (c.a.q.second)
  have fr47 : Same c p s m47 := Same.advance fr46 c.base 46 .x15 ((c.a.q.second &&& 255))
  have fr48 : Same c p s m48 := Same.advance fr47 c.base 47 .x15 (((c.a.q.second &&& 255) <<< 8))
  have fr49 : Same c p s m49 := Same.advance fr48 c.base 48 .x16 (c.a.q.second)
  have fr50 : Same c p s m50 := Same.advance fr49 c.base 49 .x16 ((c.a.q.second >>> 8))
  have fr51 : Same c p s m51 := Same.advance fr50 c.base 50 .x16 (((c.a.q.second >>> 8) &&& 255))
  have fr52 : Same c p s m52 := Same.advance fr51 c.base 51 .x15 ((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)))
  have fr53 : Same c p s m53 := Same.advance fr52 c.base 52 .x15 (((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8))
  have fr54 : Same c p s m54 := Same.advance fr53 c.base 53 .x16 (c.a.q.second)
  have fr55 : Same c p s m55 := Same.advance fr54 c.base 54 .x16 ((c.a.q.second >>> 16))
  have fr56 : Same c p s m56 := Same.advance fr55 c.base 55 .x16 (((c.a.q.second >>> 16) &&& 255))
  have fr57 : Same c p s m57 := Same.advance fr56 c.base 56 .x15 ((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)))
  have fr58 : Same c p s m58 := Same.advance fr57 c.base 57 .x15 (((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8))
  have fr59 : Same c p s m59 := Same.advance fr58 c.base 58 .x16 (c.a.q.second)
  have fr60 : Same c p s m60 := Same.advance fr59 c.base 59 .x16 ((c.a.q.second >>> 24))
  have fr61 : Same c p s m61 := Same.advance fr60 c.base 60 .x16 (((c.a.q.second >>> 24) &&& 255))
  have fr62 : Same c p s m62 := Same.advance fr61 c.base 61 .x15 ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255)))
  have fr63 : Same c p s m63 := store_frame e fr62 ok62
  have fr64 : Same c p s m64 := Same.advance fr63 c.base 63 .x16 (kind c.a.q)
  have mem : view p m64 = ((view p t).write64 (c.frame+40) ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255)))) := by
    simp only [m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,kept_view,store_view e]
  have saved : Slots c s (view p m64) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 40 (by decide) (by decide) (by decide) ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255))))
  refine ⟨m64,(r44 (r45 (r46 (r47 (r48 (r49 (r50 (r51 (r52 (r53 (r54 (r55 (r56 (r57 (r58 (r59 (r60 (r61 (r62 (r63 (.done _))))))))))))))))))))),⟨⟨l64.stable,fr64,saved⟩,l64.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m64,m63,m62,m61,m60,m59,m58,m57,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in4]


theorem fetchID (e : Boundary c p s)
    (h : At c p s t (c.base+272))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (val64 : (view p t).read64 (c.frame+72) = wire c.a.q) :
    ∃ u, Segment c.base c.caller t (fetchIDEvents c) u ∧ At c p s u (c.base+276) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x15 = some (wire c.a.q) := by
  let m68 := t
  have l68 : Live c p s m68 68 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p68_2 : m68.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok68 : c.access (c.frame+72) 8 := ⟨rfl,(.inl ⟨72,by decide,by decide,by decide,rfl⟩)⟩
  have value68 : loadWord p m68 (c.frame+72) = wire c.a.q := by
    rw [readView]
    simp only [m68,kept_view,store_view e]
    exact val64
  let m69 := advanceRegister c.base 68 m68 .x15 (wire c.a.q)
  obtain ⟨h68,l69⟩ := l68.load (j:=69) (ptr:=c.frame) (a:=c.frame+72) (word:=wire c.a.q) e
    (.Regidx 2) (.Regidx 15) 72 .x15 id rfl ok68 (e.readAligned _ _ ok68) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p68_2)) value68 put15 rfl (by decide) rfl
  have r68 : Recorded c (event c.base 68 (some (c.frame+72,8))) m68 m69 := by
    apply h68.recorded
    change event c.base 68 ((m68.regs.get? .x2).map fun a => (a+72#64,8)) = _
    rw [p68_2]; rfl
  have fr69 : Same c p s m69 := Same.advance h.frame c.base 68 .x15 (wire c.a.q)
  have mem : view p m69 = (view p t) := by
    simp only [m69,m68,kept_view,store_view e]
  have saved : Slots c s (view p m69) := by
    simp only [mem]
    exact h.saved
  refine ⟨m69,(r68 (.done _)),⟨⟨l69.stable,fr69,saved⟩,l69.pc,?_⟩,mem,?_,?_⟩
  all_goals simp (disch := decide) only [m69,m68,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


theorem chooseArgs (e : Boundary c p s)
    (h : At c p s t (c.base+280))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (val66 : (view p t).read64 (c.frame+48) = word (offset c.a.q))
    (val68 : (view p t).read64 (c.frame+112) = flags c.a.q) :
    ∃ u, Segment c.base c.caller t (chooseArgsEvents c) u ∧ At c p s u (c.base+316) ∧
      (view p u) = (((view p t).write64 (c.frame+64) (word (offset c.a.q))).write64 (c.frame+80) (((1#64) - (flags c.a.q &&& 1)))) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+64) ∧
      u.regs.get? .x12 = some (c.frame+88) := by
  let m70 := t
  have l70 : Live c p s m70 70 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p70_2 : m70.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok70 : c.access (c.frame+48) 8 := ⟨rfl,(.inl ⟨48,by decide,by decide,by decide,rfl⟩)⟩
  have value70 : loadWord p m70 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m70,kept_view,store_view e]
    exact val66
  let m71 := advanceRegister c.base 70 m70 .x16 (word (offset c.a.q))
  obtain ⟨h70,l71⟩ := l70.load (j:=71) (ptr:=c.frame) (a:=c.frame+48) (word:=word (offset c.a.q)) e
    (.Regidx 2) (.Regidx 16) 48 .x16 id rfl ok70 (e.readAligned _ _ ok70) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p70_2)) value70 put16 rfl (by decide) rfl
  have r70 : Recorded c (event c.base 70 (some (c.frame+48,8))) m70 m71 := by
    apply h70.recorded
    change event c.base 70 ((m70.regs.get? .x2).map fun a => (a+48#64,8)) = _
    rw [p70_2]; rfl
  have p71_2 : m71.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have p71_16 : m71.regs.get? .x16 = some (word (offset c.a.q)) := by
    simp (disch := decide) only [m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok71 : c.writable (c.frame+64) := (.inl ⟨64,by decide,by decide,by decide,rfl⟩)
  let m72 := storeAdvanced p c.base 71 m71 (c.frame+64) (word (offset c.a.q))
  obtain ⟨h71,l72⟩ := l71.store (j:=72) (ptr:=c.frame) (a:=c.frame+64) (word:=word (offset c.a.q)) e
    (.Regidx 16) (.Regidx 2) 64 rfl ok71 (e.writeAligned _ ok71) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p71_2)) (reg16 _ _ ((prepare_read (by decide)).trans p71_16)) rfl
  have r71 : Recorded c (event c.base 71 (some (c.frame+64,8))) m71 m72 := by
    apply h71.recorded
    change event c.base 71 ((m71.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p71_2]; rfl
  have p72_2 : m72.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m72,m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok72 : c.access (c.frame+112) 8 := ⟨rfl,(.inl ⟨112,by decide,by decide,by decide,rfl⟩)⟩
  have value72 : loadWord p m72 (c.frame+112) = flags c.a.q := by
    rw [readView]
    simp only [m72,m71,m70,kept_view,store_view e]
    rw [savedWord e _ (c.frame+64) (c.frame+112) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨112,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val68
  let m73 := advanceRegister c.base 72 m72 .x15 (flags c.a.q)
  obtain ⟨h72,l73⟩ := l72.load (j:=73) (ptr:=c.frame) (a:=c.frame+112) (word:=flags c.a.q) e
    (.Regidx 2) (.Regidx 15) 112 .x15 id rfl ok72 (e.readAligned _ _ ok72) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p72_2)) value72 put15 rfl (by decide) rfl
  have r72 : Recorded c (event c.base 72 (some (c.frame+112,8))) m72 m73 := by
    apply h72.recorded
    change event c.base 72 ((m72.regs.get? .x2).map fun a => (a+112#64,8)) = _
    rw [p72_2]; rfl
  have p73_15 : m73.regs.get? .x15 = some (flags c.a.q) := by
    simp (disch := decide) only [m73,m72,m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex73 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 73 m73) _ (.Regidx 15) (.Regidx 15) .ANDI (flags c.a.q) 1
    (reg15 _ _ ((prepare_read (by decide)).trans p73_15)) (put15 _ _)
  let m74 := advanceRegister c.base 73 m73 .x15 ((flags c.a.q &&& 1))
  obtain ⟨h73,l74⟩ := l73.writeReg (j:=74) e .x15 ((flags c.a.q &&& 1)) rfl (by decide) rfl ex73
  have r73 : Recorded c (event c.base 73) m73 m74 := h73.recorded rfl
  have ex74 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 74 m74) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 1
    rfl (put16 _ _)
  let m75 := advanceRegister c.base 74 m74 .x16 ((1#64))
  obtain ⟨h74,l75⟩ := l74.writeReg (j:=75) e .x16 ((1#64)) rfl (by decide) rfl ex74
  have r74 : Recorded c (event c.base 74) m74 m75 := h74.recorded rfl
  have p75_16 : m75.regs.get? .x16 = some ((1#64)) := by
    simp (disch := decide) only [m75,m74,m73,m72,m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have p75_15 : m75.regs.get? .x15 = some ((flags c.a.q &&& 1)) := by
    simp (disch := decide) only [m75,m74,m73,m72,m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex75 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 75 m75) _ (.Regidx 16) (.Regidx 15) (.Regidx 16) .SUB ((1#64)) ((flags c.a.q &&& 1))
    (reg16 _ _ ((prepare_read (by decide)).trans p75_16)) (reg15 _ _ ((prepare_read (by decide)).trans p75_15)) (put16 _ _)
  let m76 := advanceRegister c.base 75 m75 .x16 (((1#64) - (flags c.a.q &&& 1)))
  obtain ⟨h75,l76⟩ := l75.writeReg (j:=76) e .x16 (((1#64) - (flags c.a.q &&& 1))) rfl (by decide) rfl ex75
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  have p76_2 : m76.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m76,m75,m74,m73,m72,m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have p76_16 : m76.regs.get? .x16 = some (((1#64) - (flags c.a.q &&& 1))) := by
    simp (disch := decide) only [m76,m75,m74,m73,m72,m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ok76 : c.writable (c.frame+80) := (.inl ⟨80,by decide,by decide,by decide,rfl⟩)
  let m77 := storeAdvanced p c.base 76 m76 (c.frame+80) (((1#64) - (flags c.a.q &&& 1)))
  obtain ⟨h76,l77⟩ := l76.store (j:=77) (ptr:=c.frame) (a:=c.frame+80) (word:=((1#64) - (flags c.a.q &&& 1))) e
    (.Regidx 16) (.Regidx 2) 80 rfl ok76 (e.writeAligned _ ok76) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p76_2)) (reg16 _ _ ((prepare_read (by decide)).trans p76_16)) rfl
  have r76 : Recorded c (event c.base 76 (some (c.frame+80,8))) m76 m77 := by
    apply h76.recorded
    change event c.base 76 ((m76.regs.get? .x2).map fun a => (a+80#64,8)) = _
    rw [p76_2]; rfl
  have p77_2 : m77.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m77,m76,m75,m74,m73,m72,m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex77 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 77 m77) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 64
    (read_x2 _ _ ((prepare_read (by decide)).trans p77_2)) (put11 _ _)
  let m78 := advanceRegister c.base 77 m77 .x11 (c.frame+64)
  obtain ⟨h77,l78⟩ := l77.writeReg (j:=78) e .x11 (c.frame+64) rfl (by decide) rfl ex77
  have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
  have p78_2 : m78.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m78,m77,m76,m75,m74,m73,m72,m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]
  have ex78 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 78 m78) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 88
    (read_x2 _ _ ((prepare_read (by decide)).trans p78_2)) (put12 _ _)
  let m79 := advanceRegister c.base 78 m78 .x12 (c.frame+88)
  obtain ⟨h78,l79⟩ := l78.writeReg (j:=79) e .x12 (c.frame+88) rfl (by decide) rfl ex78
  have r78 : Recorded c (event c.base 78) m78 m79 := h78.recorded rfl
  have fr71 : Same c p s m71 := Same.advance h.frame c.base 70 .x16 (word (offset c.a.q))
  have fr72 : Same c p s m72 := store_frame e fr71 ok71
  have fr73 : Same c p s m73 := Same.advance fr72 c.base 72 .x15 (flags c.a.q)
  have fr74 : Same c p s m74 := Same.advance fr73 c.base 73 .x15 ((flags c.a.q &&& 1))
  have fr75 : Same c p s m75 := Same.advance fr74 c.base 74 .x16 ((1#64))
  have fr76 : Same c p s m76 := Same.advance fr75 c.base 75 .x16 (((1#64) - (flags c.a.q &&& 1)))
  have fr77 : Same c p s m77 := store_frame e fr76 ok76
  have fr78 : Same c p s m78 := Same.advance fr77 c.base 77 .x11 (c.frame+64)
  have fr79 : Same c p s m79 := Same.advance fr78 c.base 78 .x12 (c.frame+88)
  have mem : view p m79 = (((view p t).write64 (c.frame+64) (word (offset c.a.q))).write64 (c.frame+80) (((1#64) - (flags c.a.q &&& 1)))) := by
    simp only [m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,kept_view,store_view e]
  have saved : Slots c s (view p m79) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (word (offset c.a.q))) 80 (by decide) (by decide) (by decide) (((1#64) - (flags c.a.q &&& 1))))
  refine ⟨m79,(r70 (r71 (r72 (r73 (r74 (r75 (r76 (r77 (r78 (.done _)))))))))),⟨⟨l79.stable,fr79,saved⟩,l79.pc,?_⟩,mem,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0]


end Libp2p.YamuxFrame.RISCV64
