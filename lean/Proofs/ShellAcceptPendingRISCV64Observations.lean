import Proofs.ShellAcceptPendingRISCV64Path

namespace Libp2p.ShellAcceptPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


theorem observe_quiet (base : Address) (i : Fin 74) (t : Machine)
    (noData : i.val ∉ [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 22, 30, 42, 47, 48, 49, 50, 55, 57, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 0 ∨ n = 8 ∨ n = 9 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 56 ∨ n = 58 ∨ n = 62 ∨ n = 64 ∨ n = 72 ∨ n = 73 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

theorem observe22 (base a : Address) (t : Machine) (pointer : t.regs.get? .x20 = some a) :
    siteObservation base 22 t = event base 22 (some (a,8)) := by
  change event base 22 ((t.regs.get? .x20).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe30 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 30 t = event base 30 (some (a+192#64,8)) := by
  change event base 30 ((t.regs.get? .x2).map (fun p => (p + 192#64,8))) = _
  rw [pointer]
  rfl

theorem observe42 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 42 t = event base 42 (some (a+200#64,8)) := by
  change event base 42 ((t.regs.get? .x2).map (fun p => (p + 200#64,8))) = _
  rw [pointer]
  rfl

theorem observe47 (base a : Address) (t : Machine) (pointer : t.regs.get? .x21 = some a) :
    siteObservation base 47 t = event base 47 (some (a+24#64,8)) := by
  change event base 47 ((t.regs.get? .x21).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe48 (base a : Address) (t : Machine) (pointer : t.regs.get? .x21 = some a) :
    siteObservation base 48 t = event base 48 (some (a+32#64,8)) := by
  change event base 48 ((t.regs.get? .x21).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe49 (base a : Address) (t : Machine) (pointer : t.regs.get? .x21 = some a) :
    siteObservation base 49 t = event base 49 (some (a+40#64,8)) := by
  change event base 49 ((t.regs.get? .x21).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe50 (base a : Address) (t : Machine) (pointer : t.regs.get? .x21 = some a) :
    siteObservation base 50 t = event base 50 (some (a+48#64,8)) := by
  change event base 50 ((t.regs.get? .x21).map (fun p => (p + 48#64,8))) = _
  rw [pointer]
  rfl

theorem observe55 (base a : Address) (t : Machine) (pointer : t.regs.get? .x20 = some a) :
    siteObservation base 55 t = event base 55 (some (a,8)) := by
  change event base 55 ((t.regs.get? .x20).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe57 (base a : Address) (t : Machine) (pointer : t.regs.get? .x21 = some a) :
    siteObservation base 57 t = event base 57 (some (a,8)) := by
  change event base 57 ((t.regs.get? .x21).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe59 (base a : Address) (t : Machine) (pointer : t.regs.get? .x21 = some a) :
    siteObservation base 59 t = event base 59 (some (a+8#64,8)) := by
  change event base 59 ((t.regs.get? .x21).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe60 (base a : Address) (t : Machine) (pointer : t.regs.get? .x21 = some a) :
    siteObservation base 60 t = event base 60 (some (a+16#64,8)) := by
  change event base 60 ((t.regs.get? .x21).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe61 (base a : Address) (t : Machine) (pointer : t.regs.get? .x18 = some a) :
    siteObservation base 61 t = event base 61 (some (a+16#64,8)) := by
  change event base 61 ((t.regs.get? .x18).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe63 (base a : Address) (t : Machine) (pointer : t.regs.get? .x18 = some a) :
    siteObservation base 63 t = event base 63 (some (a+16#64,8)) := by
  change event base 63 ((t.regs.get? .x18).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe65 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 65 t = event base 65 (some (a,8)) := by
  change event base 65 ((t.regs.get? .x2).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe66 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 66 t = event base 66 (some (a+8#64,8)) := by
  change event base 66 ((t.regs.get? .x2).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe67 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 67 t = event base 67 (some (a+16#64,8)) := by
  change event base 67 ((t.regs.get? .x2).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe68 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 68 t = event base 68 (some (a+24#64,8)) := by
  change event base 68 ((t.regs.get? .x2).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe69 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 69 t = event base 69 (some (a+32#64,8)) := by
  change event base 69 ((t.regs.get? .x2).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe70 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 70 t = event base 70 (some (a+40#64,8)) := by
  change event base 70 ((t.regs.get? .x2).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe71 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 71 t = event base 71 (some (a+48#64,8)) := by
  change event base 71 ((t.regs.get? .x2).map (fun p => (p + 48#64,8))) = _
  rw [pointer]
  rfl

end Libp2p.ShellAcceptPending.RISCV64
