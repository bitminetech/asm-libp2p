import Proofs.DontwantRISCV64Path

namespace Libp2p.Dontwant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 36) (t : Machine)
    (noData : i.val ∉ [0, 1, 3, 8, 10, 11, 13, 15, 22, 23, 33]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 34 ∨ n = 35 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 0 t = event base 0 (some (ptr + 1176#64,8)) := by
  change event base 0 ((t.regs.get? .x10).map (fun p => (p + 1176#64,8))) = _
  rw [pointer]
  rfl

theorem observe1 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 1 t = event base 1 (some (ptr,8)) := by
  change event base 1 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe3 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 3 t = event base 3 (some (ptr + 1480#64,8)) := by
  change event base 3 ((t.regs.get? .x10).map (fun p => (p + 1480#64,8))) = _
  rw [pointer]
  rfl

theorem observe8 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 8 t = event base 8 (some (ptr + 8#64,8)) := by
  change event base 8 ((t.regs.get? .x12).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe10 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 10 t = event base 10 (some (ptr + 1568#64,8)) := by
  change event base 10 ((t.regs.get? .x10).map (fun p => (p + 1568#64,8))) = _
  rw [pointer]
  rfl

theorem observe11 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 11 t = event base 11 (some (ptr + 1184#64,8)) := by
  change event base 11 ((t.regs.get? .x10).map (fun p => (p + 1184#64,8))) = _
  rw [pointer]
  rfl

theorem observe13 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x13 = some ptr) :
    siteObservation base 13 t = event base 13 (some (ptr + 8#64,8)) := by
  change event base 13 ((t.regs.get? .x13).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe15 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x13 = some ptr) :
    siteObservation base 15 t = event base 15 (some (ptr,8)) := by
  change event base 15 ((t.regs.get? .x13).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe22 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 22 t = event base 22 (some (ptr,1)) := by
  change event base 22 ((t.regs.get? .x7).map (fun p => (p + 0#64,1))) = _
  rw [pointer]
  simp

theorem observe23 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 23 t = event base 23 (some (ptr + 16#64,1)) := by
  change event base 23 ((t.regs.get? .x10).map (fun p => (p + 16#64,1))) = _
  rw [pointer]
  rfl

theorem observe33 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 33 t = event base 33 (some (ptr,8)) := by
  change event base 33 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

end Libp2p.Dontwant.RISCV64
