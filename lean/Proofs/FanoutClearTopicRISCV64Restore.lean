import Proofs.FanoutClearTopicRISCV64Advance

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open ConnHandle.RISCV64 (read_x2)

set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

def restoreSite (i : Fin 5) : Fin 39 := ⟨36 - i.val, by omega⟩

def restoreReg (i : Fin 5) : Register :=
  match i.val with | 0 => .x1 | 1 => .x9 | 2 => .x18 | 3 => .x19 | _ => .x20

def restoredWord (i : Fin 5) (v : Address) : RegisterType (restoreReg i) :=
  match i with
  | ⟨0,_⟩ => v
  | ⟨1,_⟩ => v
  | ⟨2,_⟩ => v
  | ⟨3,_⟩ => v
  | ⟨_n+4,_⟩ => v

private theorem restoreSem : ∀ i : Fin 5,
    (siteAt (restoreSite i)).scalar = .LOAD (spillImm i, .Regidx 2, savedIndices[i.val]!, false, 8) := by
  intro i
  have selected : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases selected with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem restoreOne {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (i : Fin 5) (v : Address) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base (restoreSite i)))
    (stack : t.regs.get? .x2 = some c.frameBase) (word : mappedBytes (p.view t) (c.slot i) 8 = v) :
    let u := advanceRegister c.base (restoreSite i) t (restoreReg i) (restoredWord i v)
    ClosedStep c p t u (wrapperEvent c 0 (restoreSite i)) ∧ Stable p s u ∧ Loaded c p u ∧
    u.regs.get? .PC = some (sitePC c.base ⟨37 - i.val, by omega⟩) := by
  have selected : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have assigns (w : Address) :
      (wX_bits savedIndices[i.val]! w).run (prepare c.base (restoreSite i) t) =
      .ok () (put (prepare c.base (restoreSite i) t) (restoreReg i) (restoredWord i w)) := by
    rcases selected with rfl | rfl | rfl | rfl | rfl <;> rfl
  have effective : c.frameBase + (spillImm i).signExtend 64 = c.slot i := by
    have fixed : ∀ n : Fin 5, (spillImm n).signExtend 64 = BitVec.ofNat 64 (8 * n.val : Nat) := by decide
    exact congrArg (c.frameBase + ·) (fixed i)
  have notNext : ∀ j : Fin 5, .nextPC ≠ restoreReg j := by decide
  have volatileReg : ∀ j : Fin 5, volatile (restoreReg j) = true := by decide
  have bound : i.val < 8 := by omega
  have access := e.closedLoad stable loaded (restoreSite i) pc (.Regidx 2) savedIndices[i.val]!
    (restoreReg i) (restoredWord i) (spillImm i) c.frameBase (c.slot i) (restoreSem i)
    (read_x2 _ _ ((prepareRead (by decide)).trans stack)) (Or.inl (Or.inl ⟨⟨i,bound⟩,rfl⟩))
    effective (slotAligned e ⟨i,bound⟩) assigns (notNext i) (volatileReg i)
  dsimp only at access
  rw [word] at access
  have observation : observed c.base (siteAt (restoreSite i)) t = wrapperEvent c 0 (restoreSite i) := by
    rcases selected with rfl | rfl | rfl | rfl | rfl <;>
      change (⟨_, _, (t.regs.get? .x2).map (fun sp => _)⟩ : Observation) = _ <;>
      rw [stack] <;> rfl
  have widths : ∀ j : Fin 5, (siteAt (restoreSite j)).offset + (siteAt (restoreSite j)).encoding.width =
      (siteAt ⟨37 - j.val, by have := j.isLt; omega⟩).offset := by
    intro j
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases casesJ with rfl | rfl | rfl | rfl | rfl <;> rfl
  have next : sequential c.base (restoreSite i) = sitePC c.base ⟨37 - i.val, by omega⟩ := by
    simp only [sequential, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, widths]
  refine ⟨observation ▸ access.1, access.2.1, access.2.2, ?_⟩
  rw [← next]
  exact read_put _ _ _

end Libp2p.FanoutClearTopic.RISCV64
