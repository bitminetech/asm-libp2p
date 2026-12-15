import Proofs.AllocSlotRISCV64Path

namespace Libp2p.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 25) (t : Machine)
    (noData : i.val ∉ [0, 1, 2, 5, 15, 19, 22]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 20 ∨ n = 21 ∨ n = 23 ∨ n = 24 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 0 t = event base 0 (some (ptr,8)) := by
  change event base 0 ((t.regs.get? .x10).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe1 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 1 t = event base 1 (some ((ptr + 8),8)) := by
  change event base 1 ((t.regs.get? .x10).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe2 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 2 t = event base 2 (some ((ptr + 16),8)) := by
  change event base 2 ((t.regs.get? .x10).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe5 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x16 = some ptr) :
    siteObservation base 5 t = event base 5 (some (ptr,8)) := by
  change event base 5 ((t.regs.get? .x16).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe15 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x16 = some ptr) :
    siteObservation base 15 t = event base 15 (some (ptr,8)) := by
  change event base 15 ((t.regs.get? .x16).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe19 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x16 = some ptr) :
    siteObservation base 19 t = event base 19 (some (ptr,8)) := by
  change event base 19 ((t.regs.get? .x16).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe22 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 22 t = event base 22 (some (ptr,8)) := by
  change event base 22 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

end Libp2p.AllocSlot.RISCV64
