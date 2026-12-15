import Proofs.IdxFindRISCV64Path

namespace Libp2p.IdxFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 35) (t : Machine)
    (noData : i.val ∉ [0, 2, 3, 5, 6, 7, 11, 16, 22, 23, 32]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 1 ∨ n = 4 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 33 ∨ n = 34 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 0 t = event base 0 (some (ptr,8)) := by
  change event base 0 ((t.regs.get? .x11).map (fun p => (p + 0#64,8))) = _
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

theorem observe5 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 5 t = event base 5 (some (ptr + 24#64,8)) := by
  change event base 5 ((t.regs.get? .x11).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe6 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 6 t = event base 6 (some (ptr + 32#64,8)) := by
  change event base 6 ((t.regs.get? .x11).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe7 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 7 t = event base 7 (some (ptr + 40#64,8)) := by
  change event base 7 ((t.regs.get? .x11).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe11 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x5 = some ptr) :
    siteObservation base 11 t = event base 11 (some (ptr,4)) := by
  change event base 11 ((t.regs.get? .x5).map (fun p => (p + 0#64,4))) = _
  rw [pointer]
  simp

theorem observe16 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x13 = some ptr) :
    siteObservation base 16 t = event base 16 (some (ptr,8)) := by
  change event base 16 ((t.regs.get? .x13).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe22 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 22 t = event base 22 (some (ptr,1)) := by
  change event base 22 ((t.regs.get? .x7).map (fun p => (p + 0#64,1))) = _
  rw [pointer]
  simp

theorem observe23 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 23 t = event base 23 (some (ptr + 8#64,1)) := by
  change event base 23 ((t.regs.get? .x10).map (fun p => (p + 8#64,1))) = _
  rw [pointer]
  rfl

theorem observe32 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 32 t = event base 32 (some (ptr,8)) := by
  change event base 32 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

end Libp2p.IdxFind.RISCV64
