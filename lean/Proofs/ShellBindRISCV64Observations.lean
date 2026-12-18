import Proofs.ShellBindRISCV64Path

namespace Libp2p.ShellBind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


theorem observe_quiet (base : Address) (i : Fin 111) (t : Machine)
    (noData : i.val ∉ [1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 21, 40, 49, 58, 69, 74, 85, 86, 90, 92, 100, 102, 103, 104, 105, 106, 107, 108]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 0 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 ∨ n = 80 ∨ n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 84 ∨ n = 87 ∨ n = 88 ∨ n = 89 ∨ n = 91 ∨ n = 93 ∨ n = 94 ∨ n = 95 ∨ n = 96 ∨ n = 97 ∨ n = 98 ∨ n = 99 ∨ n = 101 ∨ n = 109 ∨ n = 110 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

theorem observe16 (base a : Address) (t : Machine) (pointer : t.regs.get? .x19 = some a) :
    siteObservation base 16 t = event base 16 (some (a+40#64,8)) := by
  change event base 16 ((t.regs.get? .x19).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe17 (base a : Address) (t : Machine) (pointer : t.regs.get? .x9 = some a) :
    siteObservation base 17 t = event base 17 (some (a+96#64,8)) := by
  change event base 17 ((t.regs.get? .x9).map (fun p => (p + 96#64,8))) = _
  rw [pointer]
  rfl

theorem observe21 (base a : Address) (t : Machine) (pointer : t.regs.get? .x18 = some a) :
    siteObservation base 21 t = event base 21 (some (a,8)) := by
  change event base 21 ((t.regs.get? .x18).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe40 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 40 t = event base 40 (some (a+200#64,8)) := by
  change event base 40 ((t.regs.get? .x2).map (fun p => (p + 200#64,8))) = _
  rw [pointer]
  rfl

theorem observe49 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 49 t = event base 49 (some (a+200#64,8)) := by
  change event base 49 ((t.regs.get? .x2).map (fun p => (p + 200#64,8))) = _
  rw [pointer]
  rfl

theorem observe58 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 58 t = event base 58 (some (a+200#64,8)) := by
  change event base 58 ((t.regs.get? .x2).map (fun p => (p + 200#64,8))) = _
  rw [pointer]
  rfl

theorem observe69 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 69 t = event base 69 (some (a+192#64,8)) := by
  change event base 69 ((t.regs.get? .x2).map (fun p => (p + 192#64,8))) = _
  rw [pointer]
  rfl

theorem observe74 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 74 t = event base 74 (some (a+192#64,8)) := by
  change event base 74 ((t.regs.get? .x2).map (fun p => (p + 192#64,8))) = _
  rw [pointer]
  rfl

theorem observe85 (base a : Address) (t : Machine) (pointer : t.regs.get? .x9 = some a) :
    siteObservation base 85 t = event base 85 (some (a+96#64,8)) := by
  change event base 85 ((t.regs.get? .x9).map (fun p => (p + 96#64,8))) = _
  rw [pointer]
  rfl

theorem observe86 (base a : Address) (t : Machine) (pointer : t.regs.get? .x19 = some a) :
    siteObservation base 86 t = event base 86 (some (a+8#64,8)) := by
  change event base 86 ((t.regs.get? .x19).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe90 (base a : Address) (t : Machine) (pointer : t.regs.get? .x6 = some a) :
    siteObservation base 90 t = event base 90 (some (a,8)) := by
  change event base 90 ((t.regs.get? .x6).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe92 (base a : Address) (t : Machine) (pointer : t.regs.get? .x9 = some a) :
    siteObservation base 92 t = event base 92 (some (a+96#64,8)) := by
  change event base 92 ((t.regs.get? .x9).map (fun p => (p + 96#64,8))) = _
  rw [pointer]
  rfl

theorem observe100 (base a : Address) (t : Machine) (pointer : t.regs.get? .x19 = some a) :
    siteObservation base 100 t = event base 100 (some (a,8)) := by
  change event base 100 ((t.regs.get? .x19).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe102 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 102 t = event base 102 (some (a,8)) := by
  change event base 102 ((t.regs.get? .x2).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe103 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 103 t = event base 103 (some (a+8#64,8)) := by
  change event base 103 ((t.regs.get? .x2).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe104 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 104 t = event base 104 (some (a+16#64,8)) := by
  change event base 104 ((t.regs.get? .x2).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe105 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 105 t = event base 105 (some (a+24#64,8)) := by
  change event base 105 ((t.regs.get? .x2).map (fun p => (p + 24#64,8))) = _
  rw [pointer]
  rfl

theorem observe106 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 106 t = event base 106 (some (a+32#64,8)) := by
  change event base 106 ((t.regs.get? .x2).map (fun p => (p + 32#64,8))) = _
  rw [pointer]
  rfl

theorem observe107 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 107 t = event base 107 (some (a+40#64,8)) := by
  change event base 107 ((t.regs.get? .x2).map (fun p => (p + 40#64,8))) = _
  rw [pointer]
  rfl

theorem observe108 (base a : Address) (t : Machine) (pointer : t.regs.get? .x2 = some a) :
    siteObservation base 108 t = event base 108 (some (a+48#64,8)) := by
  change event base 108 ((t.regs.get? .x2).map (fun p => (p + 48#64,8))) = _
  rw [pointer]
  rfl

end Libp2p.ShellBind.RISCV64
