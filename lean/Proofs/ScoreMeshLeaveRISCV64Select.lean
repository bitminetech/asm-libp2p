import Proofs.ScoreMeshLeaveRISCV64Prepare

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

def Selected (c : Call) (p : Mapping) (s t : Machine) :=
  if charge .riscv64 c.q then Operands c p s t 35
  else At c p s t 155 (saved c p s) (finalFlags c s)

theorem selectPath (c : Call) :
    ∃ xs, Bounded c 32 xs ∧ ∀ {p s}, Boundary c p s →
      ∃ u, Segment c.base c.caller s xs u ∧ Selected c p s u := by
  obtain ⟨xs,lim,screened⟩ := screen c
  by_cases h : eligible c.q
  · obtain ⟨ys,bound,check⟩ := comparePath c
    refine ⟨_,lim.append bound,?_⟩
    intro p s e
    obtain ⟨t,pre,inRegs⟩ := screened e
    rw [Screen,if_pos h] at inRegs
    obtain ⟨u,post,out⟩ := check e inRegs
    refine ⟨u,pre.append post,?_⟩
    by_cases yes : charge .riscv64 c.q
    · rw [Selected,if_pos yes]
      have lt : Binary64.rvLess c.q.deliveries c.q.threshold = true := yes.2
      rwa [Decision,if_pos lt] at out
    · have met : ¬Binary64.rvLess c.q.deliveries c.q.threshold = true := fun lt => yes ⟨h,lt⟩
      rw [Selected,if_neg yes,finalFlags,if_neg yes,if_pos h]
      rwa [Decision,if_neg met] at out
  · refine ⟨_,lim.weaken (by decide),?_⟩
    intro p s e
    obtain ⟨u,pre,out⟩ := screened e
    have skip : ¬charge .riscv64 c.q := fun k => h k.1
    refine ⟨u,pre,?_⟩
    rw [Selected,if_neg skip,finalFlags,if_neg skip,if_neg h]
    rwa [Screen,if_neg h] at out

end Libp2p.ScoreMeshLeave.RISCV64
