import Proofs.OnUnsubscribeRISCV64Position
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem visitAdvance (e : Boundary c p s) (h : Skipping c p s t i j) (fit : j < c.a.q.peers) :
    ∃ u, Segment c.base c.caller t (nextEvents c) u ∧ Visiting c p s u i (j+1) := by
  let m86 := t
  have l86 : Live c p s m86 86 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have p86_2 : m86.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m86,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining]
  have ok86 : c.access (c.frame+40) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inr (.inl rfl))))))⟩)
  have value86 : loadWord p m86 (c.frame+40) = c.a.stride := by
    rw [readView];exact h.rack.stride
  let m87 := advanceRegister c.base 86 m86 .x16 (c.a.stride)
  obtain ⟨h86,l87⟩ := l86.load (j:=87) (ptr:=c.frame) (a:=c.frame+40) (word:=c.a.stride) e
    (.Regidx 2) (.Regidx 16) 40 .x16 id rfl ok86 (e.readAligned _ _ ok86) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p86_2)) value86 put16 rfl (by decide) rfl
  have r86 : Recorded c (event c.base 86 (some (c.frame+40,8))) m86 m87 := by
    apply h86.recorded
    change event c.base 86 ((m86.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [p86_2]; rfl
  have p87_10 : m87.regs.get? .x10 = some (c.a.cell i j) := by
    simp (disch := decide) only [m87,advance_known,advance_other,store_other,redirected,proceeded,m86,h.stack,h.cell,h.index,h.remaining]
  have p87_16 : m87.regs.get? .x16 = some (c.a.stride) := by
    simp (disch := decide) only [m87,advance_known,advance_other,store_other,redirected,proceeded,m86,h.stack,h.cell,h.index,h.remaining]
  have ex87 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 87 m87) _ (.Regidx 10) (.Regidx 16) (.Regidx 10) .ADD (c.a.cell i j) (c.a.stride)
    (reg10 _ _ ((prepare_read (by decide)).trans p87_10)) (reg16 _ _ ((prepare_read (by decide)).trans p87_16)) (put10 _ _)
  let m88 := advanceRegister c.base 87 m87 .x10 (c.a.cell i j+c.a.stride)
  obtain ⟨h87,l88⟩ := l87.writeReg (j:=88) e .x10 (c.a.cell i j+c.a.stride) rfl (by decide) rfl ex87
  have r87 : Recorded c (event c.base 87) m87 m88 := h87.recorded rfl
  have p88_15 : m88.regs.get? .x15 = some (word (c.a.q.peers - j)) := by
    simp (disch := decide) only [m88,advance_known,advance_other,store_other,redirected,proceeded,m87,m86,h.stack,h.cell,h.index,h.remaining]
  have ex88 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 88 m88) _ (.Regidx 15) (.Regidx 15) .ADDI (word (c.a.q.peers - j)) 4095
    (reg15 _ _ ((prepare_read (by decide)).trans p88_15)) (put15 _ _)
  have dec : BehaviourPenalty.RISCV64.immediateResult .ADDI (word (c.a.q.peers - j)) 4095 =
      word (c.a.q.peers - j) - 1 := by rw [BitVec.sub_eq_add_neg]; rfl
  rw [dec] at ex88
  let m89 := advanceRegister c.base 88 m88 .x15 (word (c.a.q.peers - j) - 1)
  obtain ⟨h88,l89⟩ := l88.writeReg (j:=89) e .x15 (word (c.a.q.peers - j) - 1) rfl (by decide) rfl ex88
  have r88 : Recorded c (event c.base 88) m88 m89 := h88.recorded rfl
  have p89_13 : m89.regs.get? .x13 = some (word j) := by
    simp (disch := decide) only [m89,advance_known,advance_other,store_other,redirected,proceeded,m88,m87,m86,h.stack,h.cell,h.index,h.remaining]
  have ex89 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 89 m89) _ (.Regidx 13) (.Regidx 13) .ADDI (word j) 1
    (reg13 _ _ ((prepare_read (by decide)).trans p89_13)) (put13 _ _)
  let m90 := advanceRegister c.base 89 m89 .x13 (word j + 1)
  obtain ⟨h89,l90⟩ := l89.writeReg (j:=90) e .x13 (word j + 1) rfl (by decide) rfl ex89
  have r89 : Recorded c (event c.base 89) m89 m90 := h89.recorded rfl
  let m56 := redirect c.base 90 56 m90
  obtain ⟨h90,l56⟩ := stepJump (j:=56) e l90 2097016 rfl rfl
  have r90 : Recorded c (event c.base 90) m90 m56 := h90.recorded rfl
  refine ⟨m56,?_,⟨⟨⟨⟨l56.stable,h.frame,h.saved⟩,l56.pc,?_⟩,h.rack,?_,?_,?_⟩,h.prior⟩⟩
  · exact (r86 (r87 (r88 (r89 (r90 (.done _))))))
  all_goals simp (disch := decide) only [m56,m90,m89,m88,m87,m86,advance_known,advance_other,store_other,redirected,proceeded,h.stack,h.cell,h.index,h.remaining,id,cellNext,indexStep,peerNext c.a.q fit]

end Libp2p.OnUnsubscribe.RISCV64
