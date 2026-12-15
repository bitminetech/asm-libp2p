import Proofs.PromiseKeepRISCV64Path

namespace Libp2p.PromiseKeep.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 26) (t : Machine)
    (noData : i.val ∉ [2, 4, 6, 13, 14, 20]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe2 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 2 t = event base 2 (some (ptr,8)) := by
  change event base 2 ((t.regs.get? .x10).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe4 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 4 t = event base 4 (some (ptr,8)) := by
  change event base 4 ((t.regs.get? .x11).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe6 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 6 t = event base 6 (some ((ptr + 16),8)) := by
  change event base 6 ((t.regs.get? .x11).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe13 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x17 = some ptr) :
    siteObservation base 13 t = event base 13 (some ((ptr + 8),1)) := by
  change event base 13 ((t.regs.get? .x17).map (fun p => (p + 8#64,1))) = _
  rw [pointer]
  rfl

theorem observe14 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x5 = some ptr) :
    siteObservation base 14 t = event base 14 (some ((ptr + 24),1)) := by
  change event base 14 ((t.regs.get? .x5).map (fun p => (p + 24#64,1))) = _
  rw [pointer]
  rfl

theorem observe20 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 20 t = event base 20 (some (ptr,8)) := by
  change event base 20 ((t.regs.get? .x11).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

end Libp2p.PromiseKeep.RISCV64
