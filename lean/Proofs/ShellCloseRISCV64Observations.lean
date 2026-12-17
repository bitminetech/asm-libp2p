import Proofs.ShellCloseRISCV64Path

namespace Libp2p.ShellClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


theorem observe_quiet (base : Address) (i : Fin 42) (t : Machine)
    (noData : i.val ∉ [1, 2, 3, 4, 8, 10, 17, 21, 22, 23, 26, 27, 28, 31, 33, 35, 36, 39]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 24 ∨ n = 25 ∨ n = 29 ∨ n = 30 ∨ n = 32 ∨ n = 34 ∨ n = 37 ∨ n = 38 ∨ n = 40 ∨ n = 41 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe1 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 1 t = event base 1 (some (a+56#64,8)) := by
  change event base 1 ((t.regs.get? .x2).map (fun p => (p + 56#64,8))) = _
  rw [pointer]
  rfl

theorem observe2 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 2 t = event base 2 (some (a+16#64,8)) := by
  change event base 2 ((t.regs.get? .x2).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe3 (base a : Address) (t : Machine) (pointer : t.regs.get? .x10 = some a) :
    siteObservation base 3 t = event base 3 (some (a+32#64,8)) := by
  change event base 3 ((t.regs.get? .x10).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe4 (base a : Address) (t : Machine) (pointer : t.regs.get? .x10 = some a) :
    siteObservation base 4 t = event base 4 (some (a+96#64,8)) := by
  change event base 4 ((t.regs.get? .x10).map (fun p => (p + 96#64,8))) = _
  rw [pointer]
  rfl

theorem observe8 (base a : Address) (t : Machine) (pointer : t.regs.get? .x16 = some a) :
    siteObservation base 8 t = event base 8 (some (a,8)) := by
  change event base 8 ((t.regs.get? .x16).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe10 (base a : Address) (t : Machine) (pointer : t.regs.get? .x16 = some a) :
    siteObservation base 10 t = event base 10 (some (a,8)) := by
  change event base 10 ((t.regs.get? .x16).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe17 (base a : Address) (t : Machine) (pointer : t.regs.get? .x16 = some a) :
    siteObservation base 17 t = event base 17 (some (a+16#64,8)) := by
  change event base 17 ((t.regs.get? .x16).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe21 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 21 t = event base 21 (some (a+24#64,8)) := by
  change event base 21 ((t.regs.get? .x2).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe22 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 22 t = event base 22 (some (a+32#64,8)) := by
  change event base 22 ((t.regs.get? .x2).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe23 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 23 t = event base 23 (some (a+40#64,8)) := by
  change event base 23 ((t.regs.get? .x2).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe26 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 26 t = event base 26 (some (a+24#64,8)) := by
  change event base 26 ((t.regs.get? .x2).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe27 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 27 t = event base 27 (some (a+32#64,8)) := by
  change event base 27 ((t.regs.get? .x2).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe28 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 28 t = event base 28 (some (a+40#64,8)) := by
  change event base 28 ((t.regs.get? .x2).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe31 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 31 t = event base 31 (some (a+16#64,8)) := by
  change event base 31 ((t.regs.get? .x2).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe33 (base a : Address) (t : Machine) (pointer : t.regs.get? .x10 = some a) :
    siteObservation base 33 t = event base 33 (some (a+88#64,8)) := by
  change event base 33 ((t.regs.get? .x10).map (fun p => (p + 88#64,8))) = _
  rw [pointer]
  rfl

theorem observe35 (base a : Address) (t : Machine) (pointer : t.regs.get? .x10 = some a) :
    siteObservation base 35 t = event base 35 (some (a+8#64,8)) := by
  change event base 35 ((t.regs.get? .x10).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe36 (base a : Address) (t : Machine) (pointer : t.regs.get? .x10 = some a) :
    siteObservation base 36 t = event base 36 (some (a+24#64,8)) := by
  change event base 36 ((t.regs.get? .x10).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe39 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 39 t = event base 39 (some (a+56#64,8)) := by
  change event base 39 ((t.regs.get? .x2).map (fun p => (p + 56#64,8))) = _
  rw [pointer]
  rfl

end Libp2p.ShellClose.RISCV64
