import Proofs.ScoreMeshLeaveRISCV64Safe
import Proofs.ScoreMeshLeaveRISCV64Compare

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open BehaviourPenalty.RISCV64 (branchTaken)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

def Operands (c : Call) (p : Mapping) (s t : Machine) (i : Fin 159) :=
  At c p s t i (saved c p s) (controls s) ∧
  t.regs.get? .x10 = some c.cell ∧ t.regs.get? .x13 = some c.q.threshold ∧
  t.regs.get? .x14 = some c.q.deliveries

def Screen (c : Call) (p : Mapping) (s t : Machine) :=
  if eligible c.q then Operands c p s t 19 else At c p s t 155 (saved c p s) (controls s)

theorem screen (c : Call) :
    ∃ xs, Bounded c 19 xs ∧ ∀ {p s}, Boundary c p s →
      ∃ t, Segment c.base c.caller s xs t ∧ Screen c p s t := by
  by_cases h0 : enabled c.q
  case neg =>
    refine ⟨_,((prologueBound c).append (guardDisabledTraceBound c)).weaken (by decide),?_⟩
    intro p s e
    obtain ⟨t,pre,h,a10,a11,a12,a13⟩ := beginCall e
    have b0 : branchTaken .BEQ c.q.scoring 0#64 = true := beq_iff_eq.mpr (Classical.byContradiction h0)
    have picked : ¬eligible c.q := fun h => h0 h.1.2.2
    obtain ⟨u,post,res⟩ := guardDisabled e h a13 b0
    exact ⟨u,pre.append post,by rwa [Screen,if_neg picked]⟩
  by_cases h1 : occupied c.q
  case neg =>
    refine ⟨_,((prologueBound c).append (guardEmptyTraceBound c)).weaken (by decide),?_⟩
    intro p s e
    obtain ⟨t,pre,h,a10,a11,a12,a13⟩ := beginCall e
    have b0 : branchTaken .BEQ c.q.scoring 0#64 = false := beq_eq_false_iff_ne.mpr h0
    have b1 : branchTaken .BEQ c.q.used 0#64 = true := beq_iff_eq.mpr (Classical.byContradiction h1)
    have picked : ¬eligible c.q := fun h => h1 h.1.1
    obtain ⟨u,post,res⟩ := guardEmpty e h a11 a13 b0 b1
    exact ⟨u,pre.append post,by rwa [Screen,if_neg picked]⟩
  by_cases h2 : configured c.q
  case neg =>
    refine ⟨_,((prologueBound c).append (guardAbsentTraceBound c)).weaken (by decide),?_⟩
    intro p s e
    obtain ⟨t,pre,h,a10,a11,a12,a13⟩ := beginCall e
    have b0 : branchTaken .BEQ c.q.scoring 0#64 = false := beq_eq_false_iff_ne.mpr h0
    have b1 : branchTaken .BEQ c.q.used 0#64 = false := beq_eq_false_iff_ne.mpr h1
    have b2 : branchTaken .BEQ (c.q.flags &&& 2#64) 0#64 = true := beq_iff_eq.mpr (Classical.byContradiction h2)
    have picked : ¬eligible c.q := fun h => h2 h.1.2.1
    obtain ⟨u,post,res⟩ := guardAbsent e h a11 a13 b0 b1 b2
    exact ⟨u,pre.append post,by rwa [Screen,if_neg picked]⟩
  by_cases h3 : joined c.q
  case neg =>
    refine ⟨_,((prologueBound c).append (guardOutsideTraceBound c)).weaken (by decide),?_⟩
    intro p s e
    obtain ⟨t,pre,h,a10,a11,a12,a13⟩ := beginCall e
    have b0 : branchTaken .BEQ c.q.scoring 0#64 = false := beq_eq_false_iff_ne.mpr h0
    have b1 : branchTaken .BEQ c.q.used 0#64 = false := beq_eq_false_iff_ne.mpr h1
    have b2 : branchTaken .BEQ (c.q.flags &&& 2#64) 0#64 = false := beq_eq_false_iff_ne.mpr h2
    have b3 : branchTaken .BEQ (c.q.member &&& 2#64) 0#64 = true := beq_iff_eq.mpr (Classical.byContradiction h3)
    have picked : ¬eligible c.q := fun h => h3 h.2.1
    obtain ⟨u,post,res⟩ := guardOutside e h a10 a11 a13 b0 b1 b2 b3
    exact ⟨u,pre.append post,by rwa [Screen,if_neg picked]⟩
  by_cases h4 : mature c.q
  case neg =>
    refine ⟨_,((prologueBound c).append (guardYoungTraceBound c)).weaken (by decide),?_⟩
    intro p s e
    obtain ⟨t,pre,h,a10,a11,a12,a13⟩ := beginCall e
    have b0 : branchTaken .BEQ c.q.scoring 0#64 = false := beq_eq_false_iff_ne.mpr h0
    have b1 : branchTaken .BEQ c.q.used 0#64 = false := beq_eq_false_iff_ne.mpr h1
    have b2 : branchTaken .BEQ (c.q.flags &&& 2#64) 0#64 = false := beq_eq_false_iff_ne.mpr h2
    have b3 : branchTaken .BEQ (c.q.member &&& 2#64) 0#64 = false := beq_eq_false_iff_ne.mpr h3
    have b4 : branchTaken .BGEU c.q.activation (c.q.now - c.q.graft) = true := by
      unfold mature at h4
      rw [rangeTest]
      simp [h4]
    have picked : ¬eligible c.q := fun h => h4 h.2.2
    obtain ⟨u,post,res⟩ := guardYoung e h a10 a11 a12 a13 b0 b1 b2 b3 b4
    exact ⟨u,pre.append post,by rwa [Screen,if_neg picked]⟩
  refine ⟨_,((prologueBound c).append (guardTestTraceBound c)).weaken (by decide),?_⟩
  intro p s e
  obtain ⟨t,pre,h,a10,a11,a12,a13⟩ := beginCall e
  have b0 : branchTaken .BEQ c.q.scoring 0#64 = false := beq_eq_false_iff_ne.mpr h0
  have b1 : branchTaken .BEQ c.q.used 0#64 = false := beq_eq_false_iff_ne.mpr h1
  have b2 : branchTaken .BEQ (c.q.flags &&& 2#64) 0#64 = false := beq_eq_false_iff_ne.mpr h2
  have b3 : branchTaken .BEQ (c.q.member &&& 2#64) 0#64 = false := beq_eq_false_iff_ne.mpr h3
  have b4 : branchTaken .BGEU c.q.activation (c.q.now - c.q.graft) = false := by
    unfold mature at h4
    rw [rangeTest]
    simp [h4]
  have picked : eligible c.q := ⟨⟨h1,h2,h0⟩,h3,h4⟩
  obtain ⟨u,post,res⟩ := guardTest e h a10 a11 a12 a13 b0 b1 b2 b3 b4
  exact ⟨u,pre.append post,by rwa [Screen,if_pos picked]⟩

end Libp2p.ScoreMeshLeave.RISCV64
