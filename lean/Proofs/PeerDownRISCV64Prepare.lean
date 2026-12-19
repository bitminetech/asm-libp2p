import Proofs.PeerDownRISCV64Gossip
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem prepareAction (e : Boundary c p s) (l9 : Live c p s t 9)
    (sp : t.regs.get? .x2 = some c.frame) (slots : Slots c p t) :
    ∃ u, Segment c.base c.caller t (prepareActionEvents c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some (actionPC c.base) ∧ u.regs.get? .x1 = some (c.base+64) ∧
      u.regs.get? .x2 = some c.frame ∧ controls u = controls t ∧
      u.regs.get? .x10 = some (c.a.actions) ∧ u.regs.get? .x11 = some (c.work) ∧
      u.mem = (storeWord p (storeWord p t (c.frame) (80)) (c.frame+8) (8)).mem := by
  let m9 := t
  have ex9 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 9 m9) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 80
    rfl (put5 _ _)
  let m10 := advanceRegister c.base 9 m9 .x5 (80#64)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x5 (80#64) rfl (by decide) rfl ex9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have p10_2 : m10.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m10,m9,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p10_5 : m10.regs.get? .x5 = some (80#64) := by
    simp (disch := decide) only [m10,m9,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok10 : c.writable (c.frame) := (.inl (.inl rfl))
  let m11 := storeAdvanced p c.base 10 m10 (c.frame) (80#64)
  obtain ⟨h10,l11⟩ := l10.store (j:=11) (ptr:=c.frame) (a:=c.frame) (word:=80#64) e
    (.Regidx 5) (.Regidx 2) 0 rfl ok10 (alignWrite e ok10) (by change c.frame + 0#64 = _; simp)
    (read_x2 _ _ ((prepare_read (by decide)).trans p10_2)) (reg5 _ _ ((prepare_read (by decide)).trans p10_5)) rfl
  have r10 : Recorded c (event c.base 10 (some (c.frame,8))) m10 m11 := by
    apply h10.recorded
    change event c.base 10 ((m10.regs.get? .x2).map fun a => (a+0#64,8)) = _
    rw [p10_2]; simp
  have ex11 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 11 m11) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 8
    rfl (put5 _ _)
  let m12 := advanceRegister c.base 11 m11 .x5 (8#64)
  obtain ⟨h11,l12⟩ := l11.writeReg (j:=12) e .x5 (8#64) rfl (by decide) rfl ex11
  have r11 : Recorded c (event c.base 11) m11 m12 := h11.recorded rfl
  have p12_2 : m12.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m12,m11,m10,m9,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p12_5 : m12.regs.get? .x5 = some (8#64) := by
    simp (disch := decide) only [m12,m11,m10,m9,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok12 : c.writable (c.frame+8) := (.inl (.inr (.inl rfl)))
  let m13 := storeAdvanced p c.base 12 m12 (c.frame+8) (8#64)
  obtain ⟨h12,l13⟩ := l12.store (j:=13) (ptr:=c.frame) (a:=c.frame+8) (word:=8#64) e
    (.Regidx 5) (.Regidx 2) 8 rfl ok12 (alignWrite e ok12) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p12_2)) (reg5 _ _ ((prepare_read (by decide)).trans p12_5)) rfl
  have r12 : Recorded c (event c.base 12 (some (c.frame+8,8))) m12 m13 := by
    apply h12.recorded
    change event c.base 12 ((m12.regs.get? .x2).map fun a => (a+8#64,8)) = _
    rw [p12_2]; rfl
  have p13_2 : m13.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m13,m12,m11,m10,m9,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok13 : c.readable (c.frame+64) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have value13 : loadWord p m13 (c.frame+64) = c.a.actions := by
    change loadWord p (storeWord p (storeWord p t (c.frame) (80)) (c.frame+8) (8)) (c.frame+64) = _
    rw [loadStore (t:=(storeWord p t (c.frame) (80))) (x:=c.frame+8) (y:=c.frame+64) e (.inl (.inr (.inl rfl))) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (t:=t) (x:=c.frame) (y:=c.frame+64) e (.inl (.inl rfl)) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.actions
  let m14 := advanceRegister c.base 13 m13 .x10 (c.a.actions)
  obtain ⟨h13,l14⟩ := l13.load (j:=14) (ptr:=c.frame) (a:=c.frame+64) (word:=c.a.actions) e
    (.Regidx 2) (.Regidx 10) 64 .x10 id rfl ok13 (e.aligned _ ok13) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p13_2)) value13 put10 rfl (by decide) rfl
  have r13 : Recorded c (event c.base 13 (some (c.frame+64,8))) m13 m14 := by
    apply h13.recorded
    change event c.base 13 ((m13.regs.get? .x2).map fun a => (a+64#64,8)) = _
    rw [p13_2]; rfl
  have p14_2 : m14.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m14,m13,m12,m11,m10,m9,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ex14 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 14 m14) _ (.Regidx 2) (.Regidx 11) .ADDI (c.frame) 0
    (read_x2 _ _ ((prepare_read (by decide)).trans p14_2)) (put11 _ _)
  have same14 : BehaviourPenalty.RISCV64.immediateResult .ADDI (c.frame) 0 = c.frame := by
    change c.frame + 0#64 = _
    simp
  rw [same14] at ex14
  let m15 := advanceRegister c.base 14 m14 .x11 (c.frame)
  obtain ⟨h14,l15⟩ := l14.writeReg (j:=15) e .x11 (c.frame) rfl (by decide) rfl ex14
  have r14 : Recorded c (event c.base 14) m14 m15 := h14.recorded rfl
  obtain ⟨jump,stable⟩ := transferAction e l15
  have r15 : Recorded c (event c.base 15) m15 (enterAction c.base m15) := jump.recorded rfl
  refine ⟨_,(r9 (r10 (r11 (r12 (r13 (r14 (r15 (.done _)))))))),stable,read_put _ _ _,?_,?_,?_,?_, ?_, rfl⟩
  · rw [enterAction,read_put_other _ _ _ _ (by decide),read_put,linkAction]
  all_goals simp (disch := decide) only [Call.work,controls,enterAction_other,m15,m14,m13,m12,m11,m10,m9,advance_known,advance_other,store_other,redirected,proceeded,sp]


end Libp2p.PeerDown.RISCV64
