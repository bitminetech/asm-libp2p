import Proofs.IpCountRISCV64Path

namespace Libp2p.IpCount.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 24) (t : Machine)
    (noData : i.val ∉ [0, 1, 2, 3, 4, 9, 11, 13, 15, 21]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 22 ∨ n = 23 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 0 t = event base 0 (some (ptr + 1328#64,8)) := by
  change event base 0 ((t.regs.get? .x10).map (fun p => (p + 1328#64,8))) = _
  rw [pointer]
  rfl

theorem observe1 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 1 t = event base 1 (some (ptr + 1336#64,8)) := by
  change event base 1 ((t.regs.get? .x10).map (fun p => (p + 1336#64,8))) = _
  rw [pointer]
  rfl

theorem observe2 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 2 t = event base 2 (some (ptr,8)) := by
  change event base 2 ((t.regs.get? .x11).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe3 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 3 t = event base 3 (some (ptr + 8#64,8)) := by
  change event base 3 ((t.regs.get? .x11).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe4 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 4 t = event base 4 (some (ptr + 16#64,8)) := by
  change event base 4 ((t.regs.get? .x11).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe9 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x5 = some ptr) :
    siteObservation base 9 t = event base 9 (some (ptr + 4#64,4)) := by
  change event base 9 ((t.regs.get? .x5).map (fun p => (p + 4#64,4))) = _
  rw [pointer]
  rfl

theorem observe11 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x5 = some ptr) :
    siteObservation base 11 t = event base 11 (some (ptr + 96#64,8)) := by
  change event base 11 ((t.regs.get? .x5).map (fun p => (p + 96#64,8))) = _
  rw [pointer]
  rfl

theorem observe13 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x5 = some ptr) :
    siteObservation base 13 t = event base 13 (some (ptr + 104#64,8)) := by
  change event base 13 ((t.regs.get? .x5).map (fun p => (p + 104#64,8))) = _
  rw [pointer]
  rfl

theorem observe15 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x5 = some ptr) :
    siteObservation base 15 t = event base 15 (some (ptr + 112#64,8)) := by
  change event base 15 ((t.regs.get? .x5).map (fun p => (p + 112#64,8))) = _
  rw [pointer]
  rfl

theorem observe21 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 21 t = event base 21 (some (ptr,8)) := by
  change event base 21 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

end Libp2p.IpCount.RISCV64
