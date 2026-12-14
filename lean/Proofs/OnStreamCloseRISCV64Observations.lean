import Proofs.OnStreamCloseRISCV64Path

namespace Libp2p.OnStreamClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 27) (t : Machine)
    (noData : i.val ∉ [0, 3, 7, 10, 17, 20, 24]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 18 ∨ n = 19 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 25 ∨ n = 26 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 0 t = event base 0 (some (ptr + 16#64,8)) := by
  change event base 0 ((t.regs.get? .x11).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe3 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 3 t = event base 3 (some (ptr + 1320#64,8)) := by
  change event base 3 ((t.regs.get? .x10).map (fun p => (p + 1320#64,8))) = _
  rw [pointer]
  rfl

theorem observe7 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 7 t = event base 7 (some (ptr + 1312#64,8)) := by
  change event base 7 ((t.regs.get? .x10).map (fun p => (p + 1312#64,8))) = _
  rw [pointer]
  rfl

theorem observe10 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 10 t = event base 10 (some (ptr,8)) := by
  change event base 10 ((t.regs.get? .x7).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe17 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 17 t = event base 17 (some (ptr + 32#64,8)) := by
  change event base 17 ((t.regs.get? .x7).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe20 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 20 t = event base 20 (some (ptr + 24#64,8)) := by
  change event base 20 ((t.regs.get? .x7).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe24 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 24 t = event base 24 (some (ptr + 24#64,8)) := by
  change event base 24 ((t.regs.get? .x7).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

end Libp2p.OnStreamClose.RISCV64
