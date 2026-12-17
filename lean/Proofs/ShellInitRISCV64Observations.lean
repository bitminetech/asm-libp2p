import Proofs.ShellInitRISCV64Path

namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


theorem observe_quiet (base : Address) (i : Fin 42) (t : Machine)
    (noData : i.val ∉ [1, 2, 7, 8, 9, 14, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 37, 39]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 0 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 30 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 38 ∨ n = 40 ∨ n = 41 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe1 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 1 t = event base 1 (some (a+56#64,8)) := by
  change event base 1 ((t.regs.get? .x2).map (fun p => (p + 56#64,8))) = _
  rw [pointer]
  rfl

theorem observe2 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 2 t = event base 2 (some (a+48#64,8)) := by
  change event base 2 ((t.regs.get? .x2).map (fun p => (p + 48#64,8))) = _
  rw [pointer]
  rfl

theorem observe7 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 7 t = event base 7 (some (a+48#64,8)) := by
  change event base 7 ((t.regs.get? .x2).map (fun p => (p + 48#64,8))) = _
  rw [pointer]
  rfl

theorem observe8 (base a : Address) (t : Machine) (pointer : t.regs.get? .x11 = some a) :
    siteObservation base 8 t = event base 8 (some (a,8)) := by
  change event base 8 ((t.regs.get? .x11).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe9 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 9 t = event base 9 (some (a,8)) := by
  change event base 9 ((t.regs.get? .x2).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe14 (base a : Address) (t : Machine) (pointer : t.regs.get? .x16 = some a) :
    siteObservation base 14 t = event base 14 (some (a,8)) := by
  change event base 14 ((t.regs.get? .x16).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe18 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 18 t = event base 18 (some (a+8#64,8)) := by
  change event base 18 ((t.regs.get? .x2).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe19 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 19 t = event base 19 (some (a+16#64,8)) := by
  change event base 19 ((t.regs.get? .x2).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe20 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 20 t = event base 20 (some (a+24#64,8)) := by
  change event base 20 ((t.regs.get? .x2).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe21 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 21 t = event base 21 (some (a+32#64,8)) := by
  change event base 21 ((t.regs.get? .x2).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe22 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 22 t = event base 22 (some (a+40#64,8)) := by
  change event base 22 ((t.regs.get? .x2).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe23 (base a : Address) (t : Machine) (pointer : t.regs.get? .x11 = some a) :
    siteObservation base 23 t = event base 23 (some (a+8#64,8)) := by
  change event base 23 ((t.regs.get? .x11).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe24 (base a : Address) (t : Machine) (pointer : t.regs.get? .x11 = some a) :
    siteObservation base 24 t = event base 24 (some (a+16#64,8)) := by
  change event base 24 ((t.regs.get? .x11).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe25 (base a : Address) (t : Machine) (pointer : t.regs.get? .x11 = some a) :
    siteObservation base 25 t = event base 25 (some (a+24#64,8)) := by
  change event base 25 ((t.regs.get? .x11).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe26 (base a : Address) (t : Machine) (pointer : t.regs.get? .x11 = some a) :
    siteObservation base 26 t = event base 26 (some (a+32#64,8)) := by
  change event base 26 ((t.regs.get? .x11).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe27 (base a : Address) (t : Machine) (pointer : t.regs.get? .x11 = some a) :
    siteObservation base 27 t = event base 27 (some (a+80#64,8)) := by
  change event base 27 ((t.regs.get? .x11).map (fun p => (p + 80#64,8))) = _
  rw [pointer]
  rfl

theorem observe28 (base a : Address) (t : Machine) (pointer : t.regs.get? .x11 = some a) :
    siteObservation base 28 t = event base 28 (some (a+88#64,8)) := by
  change event base 28 ((t.regs.get? .x11).map (fun p => (p + 88#64,8))) = _
  rw [pointer]
  rfl

theorem observe29 (base a : Address) (t : Machine) (pointer : t.regs.get? .x11 = some a) :
    siteObservation base 29 t = event base 29 (some (a+96#64,8)) := by
  change event base 29 ((t.regs.get? .x11).map (fun p => (p + 96#64,8))) = _
  rw [pointer]
  rfl

theorem observe31 (base a : Address) (t : Machine) (pointer : t.regs.get? .x16 = some a) :
    siteObservation base 31 t = event base 31 (some (a,8)) := by
  change event base 31 ((t.regs.get? .x16).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe32 (base a : Address) (t : Machine) (pointer : t.regs.get? .x16 = some a) :
    siteObservation base 32 t = event base 32 (some (a+16#64,8)) := by
  change event base 32 ((t.regs.get? .x16).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe33 (base a : Address) (t : Machine) (pointer : t.regs.get? .x16 = some a) :
    siteObservation base 33 t = event base 33 (some (a+24#64,8)) := by
  change event base 33 ((t.regs.get? .x16).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe37 (base a : Address) (t : Machine) (pointer : t.regs.get? .x11 = some a) :
    siteObservation base 37 t = event base 37 (some (a+72#64,8)) := by
  change event base 37 ((t.regs.get? .x11).map (fun p => (p + 72#64,8))) = _
  rw [pointer]
  rfl

theorem observe39 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 39 t = event base 39 (some (a+56#64,8)) := by
  change event base 39 ((t.regs.get? .x2).map (fun p => (p + 56#64,8))) = _
  rw [pointer]
  rfl

end Libp2p.ShellInit.RISCV64
