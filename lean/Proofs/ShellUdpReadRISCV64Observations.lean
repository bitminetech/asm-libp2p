import Proofs.ShellUdpReadRISCV64Path

namespace Libp2p.ShellUdpRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


theorem observe_quiet (base : Address) (i : Fin 66) (t : Machine)
    (noData : i.val ∉ [1, 2, 3, 4, 5, 6, 7, 10, 14, 15, 16, 17, 26, 47, 49, 50, 51, 52, 54, 57, 58, 59, 60, 61, 62, 63]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 0 ∨ n = 8 ∨ n = 9 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 48 ∨ n = 53 ∨ n = 55 ∨ n = 56 ∨ n = 64 ∨ n = 65 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

theorem observe7 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 7 t = event base 7 (some (a+48#64,8)) := by
  change event base 7 ((t.regs.get? .x2).map (fun p => (p + 48#64,8))) = _
  rw [pointer]
  rfl

theorem observe10 (base a : Address) (t : Machine) (pointer : t.regs.get? .x12 = some a) :
    siteObservation base 10 t = event base 10 (some (a,8)) := by
  change event base 10 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe14 (base a : Address) (t : Machine) (pointer : t.regs.get? .x5 = some a) :
    siteObservation base 14 t = event base 14 (some (a,8)) := by
  change event base 14 ((t.regs.get? .x5).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe15 (base a : Address) (t : Machine) (pointer : t.regs.get? .x18 = some a) :
    siteObservation base 15 t = event base 15 (some (a,8)) := by
  change event base 15 ((t.regs.get? .x18).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe16 (base a : Address) (t : Machine) (pointer : t.regs.get? .x18 = some a) :
    siteObservation base 16 t = event base 16 (some (a+8#64,8)) := by
  change event base 16 ((t.regs.get? .x18).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe17 (base a : Address) (t : Machine) (pointer : t.regs.get? .x18 = some a) :
    siteObservation base 17 t = event base 17 (some (a+16#64,8)) := by
  change event base 17 ((t.regs.get? .x18).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe26 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 26 t = event base 26 (some (a+192#64,8)) := by
  change event base 26 ((t.regs.get? .x2).map (fun p => (p + 192#64,8))) = _
  rw [pointer]
  rfl

theorem observe47 (base a : Address) (t : Machine) (pointer : t.regs.get? .x21 = some a) :
    siteObservation base 47 t = event base 47 (some (a,8)) := by
  change event base 47 ((t.regs.get? .x21).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe49 (base a : Address) (t : Machine) (pointer : t.regs.get? .x21 = some a) :
    siteObservation base 49 t = event base 49 (some (a+8#64,8)) := by
  change event base 49 ((t.regs.get? .x21).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe50 (base a : Address) (t : Machine) (pointer : t.regs.get? .x21 = some a) :
    siteObservation base 50 t = event base 50 (some (a+16#64,8)) := by
  change event base 50 ((t.regs.get? .x21).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe51 (base a : Address) (t : Machine) (pointer : t.regs.get? .x21 = some a) :
    siteObservation base 51 t = event base 51 (some (a+56#64,8)) := by
  change event base 51 ((t.regs.get? .x21).map (fun p => (p + 56#64,8))) = _
  rw [pointer]
  rfl

theorem observe52 (base a : Address) (t : Machine) (pointer : t.regs.get? .x18 = some a) :
    siteObservation base 52 t = event base 52 (some (a+16#64,8)) := by
  change event base 52 ((t.regs.get? .x18).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe54 (base a : Address) (t : Machine) (pointer : t.regs.get? .x18 = some a) :
    siteObservation base 54 t = event base 54 (some (a+16#64,8)) := by
  change event base 54 ((t.regs.get? .x18).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe57 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 57 t = event base 57 (some (a,8)) := by
  change event base 57 ((t.regs.get? .x2).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe58 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 58 t = event base 58 (some (a+8#64,8)) := by
  change event base 58 ((t.regs.get? .x2).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe59 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 59 t = event base 59 (some (a+16#64,8)) := by
  change event base 59 ((t.regs.get? .x2).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe60 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 60 t = event base 60 (some (a+24#64,8)) := by
  change event base 60 ((t.regs.get? .x2).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe61 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 61 t = event base 61 (some (a+32#64,8)) := by
  change event base 61 ((t.regs.get? .x2).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe62 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 62 t = event base 62 (some (a+40#64,8)) := by
  change event base 62 ((t.regs.get? .x2).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe63 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 63 t = event base 63 (some (a+48#64,8)) := by
  change event base 63 ((t.regs.get? .x2).map (fun p => (p + 48#64,8))) = _
  rw [pointer]
  rfl

end Libp2p.ShellUdpRead.RISCV64
