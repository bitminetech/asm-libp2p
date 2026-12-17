import Proofs.ShellDropRISCV64Path

namespace Libp2p.ShellDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellConnEvent
variable {err : Address} {l : Lease}


theorem observe_quiet (base : Address) (i : Fin 29) (t : Machine)
    (noData : i.val ∉ [0, 1, 2, 7, 8, 9, 12, 13, 15, 16, 17, 19, 20, 21]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 11 ∨ n = 14 ∨ n = 18 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 0 t = event base 0 (some (ptr,8)) := by
  change event base 0 ((t.regs.get? .x11).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe1 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 1 t = event base 1 (some (ptr + 8#64,8)) := by
  change event base 1 ((t.regs.get? .x11).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe2 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 2 t = event base 2 (some (ptr + 16#64,8)) := by
  change event base 2 ((t.regs.get? .x11).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe7 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 7 t = event base 7 (some (ptr + 8#64,8)) := by
  change event base 7 ((t.regs.get? .x10).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe8 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 8 t = event base 8 (some (ptr,8)) := by
  change event base 8 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe9 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 9 t = event base 9 (some (ptr,8)) := by
  change event base 9 ((t.regs.get? .x10).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe12 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 12 t = event base 12 (some (ptr + 16#64,8)) := by
  change event base 12 ((t.regs.get? .x11).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe13 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x14 = some ptr) :
    siteObservation base 13 t = event base 13 (some (ptr,8)) := by
  change event base 13 ((t.regs.get? .x14).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe15 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x14 = some ptr) :
    siteObservation base 15 t = event base 15 (some (ptr + 8#64,8)) := by
  change event base 15 ((t.regs.get? .x14).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe16 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x14 = some ptr) :
    siteObservation base 16 t = event base 16 (some (ptr + 16#64,8)) := by
  change event base 16 ((t.regs.get? .x14).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe17 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x14 = some ptr) :
    siteObservation base 17 t = event base 17 (some (ptr + 24#64,8)) := by
  change event base 17 ((t.regs.get? .x14).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe19 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 19 t = event base 19 (some (ptr,8)) := by
  change event base 19 ((t.regs.get? .x10).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe20 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 20 t = event base 20 (some (ptr + 16#64,8)) := by
  change event base 20 ((t.regs.get? .x10).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe21 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 21 t = event base 21 (some (ptr + 24#64,8)) := by
  change event base 21 ((t.regs.get? .x10).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

end Libp2p.ShellDrop.RISCV64
