import Models.MuxErrorRISCV64Events
import Proofs.MuxErrorRISCV64Scratch
noncomputable section

namespace Libp2p.MuxError.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem prepare (e : Boundary c p s)
    (h : At c p s t (c.base+24))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in2 : t.regs.get? .x12 = some (c.a.actions))
    (in3 : t.regs.get? .x13 = some (c.a.now)) :
    ∃ u, Segment c.base c.caller t (prepareEvents c) u ∧ At c p s u (c.base+28) ∧
      (view p u) = (view p t) ∧
      u.regs.get? .x10 = some (c.a.state) ∧
      u.regs.get? .x11 = some (c.frame+16) ∧
      u.regs.get? .x12 = some (c.a.actions) ∧
      u.regs.get? .x13 = some (c.a.now) := by
  let m6 := t
  have l6 : Live c p s m6 6 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p6_2 : m6.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in2,in3]
  have ex6 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 6 m6) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 16
    (read_x2 _ _ ((prepare_read (by decide)).trans p6_2)) (put11 _ _)
  let m7 := advanceRegister c.base 6 m6 .x11 (c.frame+16)
  obtain ⟨h6,l7⟩ := l6.writeReg (j:=7) e .x11 (c.frame+16) rfl (by decide) rfl ex6
  have r6 : Recorded c (event c.base 6) m6 m7 := h6.recorded rfl
  have fr7 : Same c p s m7 := Same.advance h.frame c.base 6 .x11 (c.frame+16)
  have mem : view p m7 = (view p t) := by
    simp only [m7,m6,kept_view,store_view e]
  have saved : Slots c s (view p m7) := by
    simp only [mem]
    exact h.saved
  refine ⟨m7,(r6 (.done _)),⟨⟨l7.stable,fr7,saved⟩,l7.pc,?_⟩,mem,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m7,m6,advance_known,advance_other,store_other,redirected,proceeded,h.stack,in0,in2,in3]


end Libp2p.MuxError.RISCV64
