import Proofs.ShellListenRISCV64Path

namespace Libp2p.ShellListen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


theorem observe_quiet (base : Address) (i : Fin 105) (t : Machine)
    (noData : i.val ∉ [1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 20, 37, 48, 59, 69, 80, 84, 86, 94, 96, 97, 98, 99, 100, 101, 102]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 0 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 ∨ n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 85 ∨ n = 87 ∨ n = 88 ∨ n = 89 ∨ n = 90 ∨ n = 91 ∨ n = 92 ∨ n = 93 ∨ n = 95 ∨ n = 103 ∨ n = 104 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

theorem observe11 (base a : Address) (t : Machine) (pointer : t.regs.get? .x19 = some a) :
    siteObservation base 11 t = event base 11 (some (a,8)) := by
  change event base 11 ((t.regs.get? .x19).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe12 (base a : Address) (t : Machine) (pointer : t.regs.get? .x19 = some a) :
    siteObservation base 12 t = event base 12 (some (a+8#64,8)) := by
  change event base 12 ((t.regs.get? .x19).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe13 (base a : Address) (t : Machine) (pointer : t.regs.get? .x19 = some a) :
    siteObservation base 13 t = event base 13 (some (a+16#64,8)) := by
  change event base 13 ((t.regs.get? .x19).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe14 (base a : Address) (t : Machine) (pointer : t.regs.get? .x19 = some a) :
    siteObservation base 14 t = event base 14 (some (a+24#64,8)) := by
  change event base 14 ((t.regs.get? .x19).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe15 (base a : Address) (t : Machine) (pointer : t.regs.get? .x19 = some a) :
    siteObservation base 15 t = event base 15 (some (a+32#64,8)) := by
  change event base 15 ((t.regs.get? .x19).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe16 (base a : Address) (t : Machine) (pointer : t.regs.get? .x9 = some a) :
    siteObservation base 16 t = event base 16 (some (a+32#64,8)) := by
  change event base 16 ((t.regs.get? .x9).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe20 (base a : Address) (t : Machine) (pointer : t.regs.get? .x18 = some a) :
    siteObservation base 20 t = event base 20 (some (a,8)) := by
  change event base 20 ((t.regs.get? .x18).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe37 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 37 t = event base 37 (some (a+200#64,8)) := by
  change event base 37 ((t.regs.get? .x2).map (fun p => (p + 200#64,8))) = _
  rw [pointer]
  rfl

theorem observe48 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 48 t = event base 48 (some (a+200#64,8)) := by
  change event base 48 ((t.regs.get? .x2).map (fun p => (p + 200#64,8))) = _
  rw [pointer]
  rfl

theorem observe59 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 59 t = event base 59 (some (a+192#64,8)) := by
  change event base 59 ((t.regs.get? .x2).map (fun p => (p + 192#64,8))) = _
  rw [pointer]
  rfl

theorem observe69 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 69 t = event base 69 (some (a+192#64,8)) := by
  change event base 69 ((t.regs.get? .x2).map (fun p => (p + 192#64,8))) = _
  rw [pointer]
  rfl

theorem observe80 (base a : Address) (t : Machine) (pointer : t.regs.get? .x9 = some a) :
    siteObservation base 80 t = event base 80 (some (a+32#64,8)) := by
  change event base 80 ((t.regs.get? .x9).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe84 (base a : Address) (t : Machine) (pointer : t.regs.get? .x6 = some a) :
    siteObservation base 84 t = event base 84 (some (a,8)) := by
  change event base 84 ((t.regs.get? .x6).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe86 (base a : Address) (t : Machine) (pointer : t.regs.get? .x9 = some a) :
    siteObservation base 86 t = event base 86 (some (a+32#64,8)) := by
  change event base 86 ((t.regs.get? .x9).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe94 (base a : Address) (t : Machine) (pointer : t.regs.get? .x19 = some a) :
    siteObservation base 94 t = event base 94 (some (a,8)) := by
  change event base 94 ((t.regs.get? .x19).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe96 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 96 t = event base 96 (some (a,8)) := by
  change event base 96 ((t.regs.get? .x2).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe97 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 97 t = event base 97 (some (a+8#64,8)) := by
  change event base 97 ((t.regs.get? .x2).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe98 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 98 t = event base 98 (some (a+16#64,8)) := by
  change event base 98 ((t.regs.get? .x2).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe99 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 99 t = event base 99 (some (a+24#64,8)) := by
  change event base 99 ((t.regs.get? .x2).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe100 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 100 t = event base 100 (some (a+32#64,8)) := by
  change event base 100 ((t.regs.get? .x2).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe101 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 101 t = event base 101 (some (a+40#64,8)) := by
  change event base 101 ((t.regs.get? .x2).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe102 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 102 t = event base 102 (some (a+48#64,8)) := by
  change event base 102 ((t.regs.get? .x2).map (fun p => (p + 48#64,8))) = _
  rw [pointer]
  rfl

end Libp2p.ShellListen.RISCV64
