import Proofs.ConnPendingRISCV64Path

namespace Libp2p.ConnPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 35) (t : Machine)
    (noData : i.val ∉ [0, 1, 3, 5, 14, 19, 22, 24, 27, 29, 32]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 20 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 26 ∨ n = 28 ∨ n = 30 ∨ n = 31 ∨ n = 33 ∨ n = 34 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 0 t = event base 0 (some (ptr + 1312#64,8)) := by
  change event base 0 ((t.regs.get? .x10).map (fun p => (p + 1312#64,8))) = _
  rw [pointer]
  rfl

theorem observe1 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 1 t = event base 1 (some (ptr + 1520#64,8)) := by
  change event base 1 ((t.regs.get? .x11).map (fun p => (p + 1520#64,8))) = _
  rw [pointer]
  rfl

theorem observe3 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 3 t = event base 3 (some (ptr + 1496#64,8)) := by
  change event base 3 ((t.regs.get? .x11).map (fun p => (p + 1496#64,8))) = _
  rw [pointer]
  rfl

theorem observe5 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 5 t = event base 5 (some (ptr + 1632#64,8)) := by
  change event base 5 ((t.regs.get? .x11).map (fun p => (p + 1632#64,8))) = _
  rw [pointer]
  rfl

theorem observe14 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 14 t = event base 14 (some (ptr + 24#64,8)) := by
  change event base 14 ((t.regs.get? .x7).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe19 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 19 t = event base 19 (some (ptr + 80#64,8)) := by
  change event base 19 ((t.regs.get? .x7).map (fun p => (p + 80#64,8))) = _
  rw [pointer]
  rfl

theorem observe22 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 22 t = event base 22 (some (ptr + 88#64,8)) := by
  change event base 22 ((t.regs.get? .x7).map (fun p => (p + 88#64,8))) = _
  rw [pointer]
  rfl

theorem observe24 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 24 t = event base 24 (some (ptr + 8#64,8)) := by
  change event base 24 ((t.regs.get? .x11).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe27 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 27 t = event base 27 (some (ptr + 64#64,8)) := by
  change event base 27 ((t.regs.get? .x7).map (fun p => (p + 64#64,8))) = _
  rw [pointer]
  rfl

theorem observe29 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 29 t = event base 29 (some (ptr + 112#64,8)) := by
  change event base 29 ((t.regs.get? .x7).map (fun p => (p + 112#64,8))) = _
  rw [pointer]
  rfl

theorem observe32 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 32 t = event base 32 (some (ptr,8)) := by
  change event base 32 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

end Libp2p.ConnPending.RISCV64
