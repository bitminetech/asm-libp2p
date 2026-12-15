import Proofs.StreamIsProposalRISCV64Path

namespace Libp2p.StreamIsProposal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 23) (t : Machine)
    (noData : i.val ∉ [1, 2, 8, 14, 15, 20]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 0 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 21 ∨ n = 22 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe1 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 1 t = event base 1 (some (ptr,8)) := by
  change event base 1 ((t.regs.get? .x11).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe2 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 2 t = event base 2 (some (ptr + 8#64,8)) := by
  change event base 2 ((t.regs.get? .x11).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe8 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x13 = some ptr) :
    siteObservation base 8 t = event base 8 (some (ptr,8)) := by
  change event base 8 ((t.regs.get? .x13).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe14 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 14 t = event base 14 (some (ptr,1)) := by
  change event base 14 ((t.regs.get? .x7).map (fun p => (p + 0#64,1))) = _
  rw [pointer]
  simp

theorem observe15 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x28 = some ptr) :
    siteObservation base 15 t = event base 15 (some (ptr + 8#64,1)) := by
  change event base 15 ((t.regs.get? .x28).map (fun p => (p + 8#64,1))) = _
  rw [pointer]
  rfl

theorem observe20 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 20 t = event base 20 (some (ptr,8)) := by
  change event base 20 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

end Libp2p.StreamIsProposal.RISCV64
