import Proofs.ScoreDeliveryRISCV64Finish
import Proofs.ScoreDeliveryRISCV64Branch
import Proofs.ObservedRISCV64
import Proofs.ScoreDeliveryReference
import Proofs.KeepOutboundRISCV64CellOps
import Proofs.SlotRISCV64Steps
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem disabled (e : Boundary c p s) (he : ¬enabled c.q) :
    ∃ u, Segment c.base c.caller s [event c.base 0 (some (c.input+8,8)), event c.base 1 (some (c.state+920,8)), event c.base 2] u ∧
      Live c p s u 13 ∧ u.mem = s.mem ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ controls u = controls s := by
  let t0 := s
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by simpa [sitePC,siteAt,sites] using e.pc⟩
  obtain ⟨peer,topic,one,scoring,start,topics,matrix,used,flags,old⟩ := e.inputs
  let t1 := advanceRegister c.base 0 t0 .x12 (word c.q.topic)
  obtain ⟨h0,l1⟩ := l0.load (j:=1) (ptr:=c.input) (a:=c.input+8) (word:=word c.q.topic) e
    (.Regidx 11) (.Regidx 12) 8 .x12 id rfl ⟨rfl,Or.inl rfl⟩ (aligned_offset _ 8 e.inputAligned (by decide)) rfl
    (reg11 _ _ ((prepare_read (by decide)).trans e.inputPtr)) topic put12 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.input+8,8))) t0 t1 := by
    apply h0.recorded
    change event c.base 0 ((t0.regs.get? .x11).map (fun x => (x + 8#64,8))) = _
    rw [e.inputPtr]; rfl
  have r10at1 : t1.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [t1,advance_other,proceeded,redirected]
    exact e.statePtr
  let t2 := advanceRegister c.base 1 t1 .x13 (c.q.scoring)
  obtain ⟨h1,l2⟩ := l1.load (j:=2) (ptr:=c.state) (a:=c.state+920) (word:=c.q.scoring) e
    (.Regidx 10) (.Regidx 13) 920 .x13 id rfl ⟨rfl,Or.inr (Or.inl rfl)⟩ (aligned_offset _ 920 e.stateAligned (by decide)) rfl
    (reg10 _ _ ((prepare_read (by decide)).trans r10at1)) scoring put13 rfl (by decide) rfl
  have edge1 : Recorded c (event c.base 1 (some (c.state+920,8))) t1 t2 := by
    apply h1.recorded
    change event c.base 1 ((t1.regs.get? .x10).map (fun x => (x + 920#64,8))) = _
    rw [r10at1]; rfl
  have ex2 := branch2 e l2 (advance_known _ _ _ _ _ (by decide))
  dsimp only at ex2
  erw [if_pos (Classical.byContradiction he)] at ex2
  let t3 := redirect c.base 2 13 t2
  obtain ⟨h2,l3⟩ := l2.taken (j:=13) e ex2
  have edge2 : Recorded c (event c.base 2) t2 t3 := h2.recorded rfl
  refine ⟨t3,?_,l3,rfl,?_,?_,?_⟩
  case refine_2 => simpa (disch := decide) only [t3,t2,t1,t0,advance_other,redirected,proceeded] using e.stackPtr
  case refine_3 => simpa (disch := decide) only [t3,t2,t1,t0,advance_other,redirected,proceeded] using e.returnPtr
  case refine_4 => simp (disch := decide) only [controls,t3,t2,t1,t0,advance_other,redirected,proceeded]
  exact edge0 (edge1 (edge2 (.done _)))

end Libp2p.ScoreDelivery.RISCV64
