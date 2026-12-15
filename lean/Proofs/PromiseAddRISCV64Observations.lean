import Proofs.PromiseAddRISCV64Path

namespace Libp2p.PromiseAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 26) (t : Machine)
    (noData : i.val ∉ [3, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 12 ∨ n = 24 ∨ n = 25 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe3 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 3 t = event base 3 (some (ptr,8)) := by
  change event base 3 ((t.regs.get? .x11).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe8 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 8 t = event base 8 (some (ptr,8)) := by
  change event base 8 ((t.regs.get? .x10).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe9 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 9 t = event base 9 (some (ptr,8)) := by
  change event base 9 ((t.regs.get? .x11).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe10 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 10 t = event base 10 (some ((ptr + 8),8)) := by
  change event base 10 ((t.regs.get? .x10).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe11 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 11 t = event base 11 (some ((ptr + 56),8)) := by
  change event base 11 ((t.regs.get? .x10).map (fun p => (p + 56#64,8))) = _
  rw [pointer]
  rfl

theorem observe13 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 13 t = event base 13 (some ((ptr + 8),8)) := by
  change event base 13 ((t.regs.get? .x11).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe14 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 14 t = event base 14 (some ((ptr + 16),8)) := by
  change event base 14 ((t.regs.get? .x10).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe15 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 15 t = event base 15 (some ((ptr + 16),8)) := by
  change event base 15 ((t.regs.get? .x11).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe16 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 16 t = event base 16 (some ((ptr + 24),8)) := by
  change event base 16 ((t.regs.get? .x10).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe17 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 17 t = event base 17 (some ((ptr + 24),8)) := by
  change event base 17 ((t.regs.get? .x11).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe18 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 18 t = event base 18 (some ((ptr + 32),8)) := by
  change event base 18 ((t.regs.get? .x10).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe19 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 19 t = event base 19 (some ((ptr + 32),8)) := by
  change event base 19 ((t.regs.get? .x11).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe20 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 20 t = event base 20 (some ((ptr + 40),8)) := by
  change event base 20 ((t.regs.get? .x10).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe21 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 21 t = event base 21 (some ((ptr + 40),8)) := by
  change event base 21 ((t.regs.get? .x11).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe22 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 22 t = event base 22 (some ((ptr + 48),8)) := by
  change event base 22 ((t.regs.get? .x10).map (fun p => (p + 48#64,8))) = _
  rw [pointer]
  rfl

theorem observe23 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 23 t = event base 23 (some ((ptr + 48),8)) := by
  change event base 23 ((t.regs.get? .x11).map (fun p => (p + 48#64,8))) = _
  rw [pointer]
  rfl

end Libp2p.PromiseAdd.RISCV64
