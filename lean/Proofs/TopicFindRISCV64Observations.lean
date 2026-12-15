import Proofs.TopicFindRISCV64Path

namespace Libp2p.TopicFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 29) (t : Machine)
    (noData : i.val ∉ [0, 2, 3, 8, 9, 17, 18, 26]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 1 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 27 ∨ n = 28 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 0 t = event base 0 (some (ptr + 1344#64,8)) := by
  change event base 0 ((t.regs.get? .x10).map (fun p => (p + 1344#64,8))) = _
  rw [pointer]
  rfl

theorem observe2 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 2 t = event base 2 (some (ptr + 1352#64,8)) := by
  change event base 2 ((t.regs.get? .x10).map (fun p => (p + 1352#64,8))) = _
  rw [pointer]
  rfl

theorem observe3 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 3 t = event base 3 (some (ptr,8)) := by
  change event base 3 ((t.regs.get? .x11).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe8 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x13 = some ptr) :
    siteObservation base 8 t = event base 8 (some (ptr + 16#64,8)) := by
  change event base 8 ((t.regs.get? .x13).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe9 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x13 = some ptr) :
    siteObservation base 9 t = event base 9 (some (ptr,8)) := by
  change event base 9 ((t.regs.get? .x13).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe17 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x7 = some ptr) :
    siteObservation base 17 t = event base 17 (some (ptr,1)) := by
  change event base 17 ((t.regs.get? .x7).map (fun p => (p + 0#64,1))) = _
  rw [pointer]
  simp

theorem observe18 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x28 = some ptr) :
    siteObservation base 18 t = event base 18 (some (ptr + 24#64,1)) := by
  change event base 18 ((t.regs.get? .x28).map (fun p => (p + 24#64,1))) = _
  rw [pointer]
  rfl

theorem observe26 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 26 t = event base 26 (some (ptr,8)) := by
  change event base 26 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

end Libp2p.TopicFind.RISCV64
