import Proofs.MsProtoPutRISCV64Path

namespace Libp2p.MsProtoPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 27) (t : Machine)
    (noData : i.val ∉ [0, 1, 4, 9, 13, 17, 19, 24]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 25 ∨ n = 26 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 0 t = event base 0 (some (ptr,8)) := by
  change event base 0 ((t.regs.get? .x10).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe1 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 1 t = event base 1 (some (ptr + 8#64,8)) := by
  change event base 1 ((t.regs.get? .x10).map (fun p => (p + 8#64,8))) = _
  rw [pointer]
  rfl

theorem observe4 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 4 t = event base 4 (some (ptr + 8#64,1)) := by
  change event base 4 ((t.regs.get? .x12).map (fun p => (p + 8#64,1))) = _
  rw [pointer]
  rfl

theorem observe9 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x15 = some ptr) :
    siteObservation base 9 t = event base 9 (some (ptr,1)) := by
  change event base 9 ((t.regs.get? .x15).map (fun p => (p + 0#64,1))) = _
  rw [pointer]
  simp

theorem observe13 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 13 t = event base 13 (some (ptr,8)) := by
  change event base 13 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe17 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x17 = some ptr) :
    siteObservation base 17 t = event base 17 (some (ptr,1)) := by
  change event base 17 ((t.regs.get? .x17).map (fun p => (p + 0#64,1))) = _
  rw [pointer]
  simp

theorem observe19 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x16 = some ptr) :
    siteObservation base 19 t = event base 19 (some (ptr,1)) := by
  change event base 19 ((t.regs.get? .x16).map (fun p => (p + 0#64,1))) = _
  rw [pointer]
  simp

theorem observe24 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x16 = some ptr) :
    siteObservation base 24 t = event base 24 (some (ptr,1)) := by
  change event base 24 ((t.regs.get? .x16).map (fun p => (p + 0#64,1))) = _
  rw [pointer]
  simp

end Libp2p.MsProtoPut.RISCV64
