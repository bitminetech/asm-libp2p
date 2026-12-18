import Proofs.ShellFlushRISCV64Path

namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


theorem observe_quiet (base : Address) (i : Fin 79) (t : Machine)
    (noData : i.val ∉ [1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 21, 40, 41, 42, 43, 44, 46, 50, 53, 55, 56, 57, 67, 71, 72, 73, 74, 75, 76]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 0 ∨ n = 7 ∨ n = 8 ∨ n = 10 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 45 ∨ n = 47 ∨ n = 48 ∨ n = 49 ∨ n = 51 ∨ n = 52 ∨ n = 54 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 68 ∨ n = 69 ∨ n = 70 ∨ n = 77 ∨ n = 78 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe1 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 1 t = event base 1 (some (a,8)) := by
  change event base 1 ((t.regs.get? .x2).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe2 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 2 t = event base 2 (some (a+8#64,8)) := by
  change event base 2 ((t.regs.get? .x2).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe3 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 3 t = event base 3 (some (a+16#64,8)) := by
  change event base 3 ((t.regs.get? .x2).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe4 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 4 t = event base 4 (some (a+24#64,8)) := by
  change event base 4 ((t.regs.get? .x2).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe5 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 5 t = event base 5 (some (a+32#64,8)) := by
  change event base 5 ((t.regs.get? .x2).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe6 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 6 t = event base 6 (some (a+40#64,8)) := by
  change event base 6 ((t.regs.get? .x2).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe9 (base a : Address) (t : Machine) (pointer : t.regs.get? .x9 = some a) :
    siteObservation base 9 t = event base 9 (some (a+24#64,8)) := by
  change event base 9 ((t.regs.get? .x9).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe11 (base a : Address) (t : Machine) (pointer : t.regs.get? .x18 = some a) :
    siteObservation base 11 t = event base 11 (some (a,8)) := by
  change event base 11 ((t.regs.get? .x18).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe12 (base a : Address) (t : Machine) (pointer : t.regs.get? .x18 = some a) :
    siteObservation base 12 t = event base 12 (some (a+8#64,8)) := by
  change event base 12 ((t.regs.get? .x18).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe13 (base a : Address) (t : Machine) (pointer : t.regs.get? .x18 = some a) :
    siteObservation base 13 t = event base 13 (some (a+16#64,8)) := by
  change event base 13 ((t.regs.get? .x18).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe21 (base a : Address) (t : Machine) (pointer : t.regs.get? .x9 = some a) :
    siteObservation base 21 t = event base 21 (some (a,8)) := by
  change event base 21 ((t.regs.get? .x9).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe40 (base a : Address) (t : Machine) (pointer : t.regs.get? .x10 = some a) :
    siteObservation base 40 t = event base 40 (some (a,8)) := by
  change event base 40 ((t.regs.get? .x10).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe41 (base a : Address) (t : Machine) (pointer : t.regs.get? .x10 = some a) :
    siteObservation base 41 t = event base 41 (some (a+8#64,8)) := by
  change event base 41 ((t.regs.get? .x10).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe42 (base a : Address) (t : Machine) (pointer : t.regs.get? .x10 = some a) :
    siteObservation base 42 t = event base 42 (some (a+16#64,8)) := by
  change event base 42 ((t.regs.get? .x10).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe43 (base a : Address) (t : Machine) (pointer : t.regs.get? .x10 = some a) :
    siteObservation base 43 t = event base 43 (some (a+24#64,8)) := by
  change event base 43 ((t.regs.get? .x10).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe44 (base a : Address) (t : Machine) (pointer : t.regs.get? .x10 = some a) :
    siteObservation base 44 t = event base 44 (some (a+32#64,8)) := by
  change event base 44 ((t.regs.get? .x10).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe46 (base a : Address) (t : Machine) (pointer : t.regs.get? .x10 = some a) :
    siteObservation base 46 t = event base 46 (some (a+40#64,8)) := by
  change event base 46 ((t.regs.get? .x10).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe50 (base a : Address) (t : Machine) (pointer : t.regs.get? .x9 = some a) :
    siteObservation base 50 t = event base 50 (some (a+24#64,8)) := by
  change event base 50 ((t.regs.get? .x9).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe53 (base a : Address) (t : Machine) (pointer : t.regs.get? .x9 = some a) :
    siteObservation base 53 t = event base 53 (some (a+8#64,8)) := by
  change event base 53 ((t.regs.get? .x9).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe55 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 55 t = event base 55 (some (a+112#64,8)) := by
  change event base 55 ((t.regs.get? .x2).map (fun p => (p + 112#64,8))) = _
  rw [pointer]
  rfl

theorem observe56 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 56 t = event base 56 (some (a+120#64,8)) := by
  change event base 56 ((t.regs.get? .x2).map (fun p => (p + 120#64,8))) = _
  rw [pointer]
  rfl

theorem observe57 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 57 t = event base 57 (some (a+128#64,8)) := by
  change event base 57 ((t.regs.get? .x2).map (fun p => (p + 128#64,8))) = _
  rw [pointer]
  rfl

theorem observe67 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 67 t = event base 67 (some (a+112#64,8)) := by
  change event base 67 ((t.regs.get? .x2).map (fun p => (p + 112#64,8))) = _
  rw [pointer]
  rfl

theorem observe71 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 71 t = event base 71 (some (a,8)) := by
  change event base 71 ((t.regs.get? .x2).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe72 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 72 t = event base 72 (some (a+8#64,8)) := by
  change event base 72 ((t.regs.get? .x2).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe73 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 73 t = event base 73 (some (a+16#64,8)) := by
  change event base 73 ((t.regs.get? .x2).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe74 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 74 t = event base 74 (some (a+24#64,8)) := by
  change event base 74 ((t.regs.get? .x2).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe75 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 75 t = event base 75 (some (a+32#64,8)) := by
  change event base 75 ((t.regs.get? .x2).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe76 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 76 t = event base 76 (some (a+40#64,8)) := by
  change event base 76 ((t.regs.get? .x2).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

end Libp2p.ShellFlush.RISCV64
