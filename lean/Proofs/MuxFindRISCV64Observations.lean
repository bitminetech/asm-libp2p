import Proofs.MuxFindRISCV64Path

namespace Libp2p.MuxFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 21) (t : Machine)
    (noData : i.val ∉ [0, 1, 2, 3, 10, 12, 15, 18]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 16 ∨ n = 17 ∨ n = 19 ∨ n = 20 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 0 t = event base 0 (some (ptr + 1312#64,8)) := by
  change event base 0 ((t.regs.get? .x10).map (fun p => (p + 1312#64,8))) = _
  rw [pointer]
  rfl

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

theorem observe3 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 3 t = event base 3 (some (ptr + 16#64,8)) := by
  change event base 3 ((t.regs.get? .x11).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe10 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 10 t = event base 10 (some (ptr + 16#64,8)) := by
  change event base 10 ((t.regs.get? .x7).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe12 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 12 t = event base 12 (some (ptr + 24#64,8)) := by
  change event base 12 ((t.regs.get? .x7).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe15 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 15 t = event base 15 (some (ptr + 112#64,8)) := by
  change event base 15 ((t.regs.get? .x7).map (fun p => (p + 112#64,8))) = _
  rw [pointer]
  rfl

theorem observe18 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 18 t = event base 18 (some (ptr,8)) := by
  change event base 18 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

end Libp2p.MuxFind.RISCV64
