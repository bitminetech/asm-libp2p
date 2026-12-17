import Proofs.ShellClockRISCV64Path

namespace Libp2p.ShellClock.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


theorem observe_quiet (base : Address) (i : Fin 34) (t : Machine)
    (noData : i.val ∉ [6, 7, 13, 15, 21, 22]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe6 (base state : Address) (t : Machine) (pointer : t.regs.get? .x16 = some state) :
    siteObservation base 6 t = event base 6 (some ((state+8#64),8)) := by
  change event base 6 ((t.regs.get? .x16).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe7 (base state : Address) (t : Machine) (pointer : t.regs.get? .x16 = some state) :
    siteObservation base 7 t = event base 7 (some ((state+16#64),8)) := by
  change event base 7 ((t.regs.get? .x16).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe13 (base state : Address) (t : Machine) (pointer : t.regs.get? .x16 = some state) :
    siteObservation base 13 t = event base 13 (some ((state+40#64),8)) := by
  change event base 13 ((t.regs.get? .x16).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe15 (base state : Address) (t : Machine) (pointer : t.regs.get? .x16 = some state) :
    siteObservation base 15 t = event base 15 (some (state,8)) := by
  change event base 15 ((t.regs.get? .x16).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe21 (base state : Address) (t : Machine) (pointer : t.regs.get? .x16 = some state) :
    siteObservation base 21 t = event base 21 (some ((state+8#64),8)) := by
  change event base 21 ((t.regs.get? .x16).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe22 (base state : Address) (t : Machine) (pointer : t.regs.get? .x16 = some state) :
    siteObservation base 22 t = event base 22 (some ((state+48#64),8)) := by
  change event base 22 ((t.regs.get? .x16).map (fun p => (p + 48#64,8))) = _
  rw [pointer]
  rfl

end Libp2p.ShellClock.RISCV64
