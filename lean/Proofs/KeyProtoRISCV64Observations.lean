import Proofs.KeyProtoRISCV64Path

namespace Libp2p.KeyProto.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 23) (t : Machine)
    (noData : i.val ∉ [0, 1, 4, 6, 8, 9, 11, 16, 18]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 10 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

theorem observe6 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 6 t = event base 6 (some (ptr + 9#64,1)) := by
  change event base 6 ((t.regs.get? .x12).map (fun p => (p + 9#64,1))) = _
  rw [pointer]
  rfl

theorem observe8 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 8 t = event base 8 (some (ptr + 10#64,1)) := by
  change event base 8 ((t.regs.get? .x12).map (fun p => (p + 10#64,1))) = _
  rw [pointer]
  rfl

theorem observe9 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 9 t = event base 9 (some (ptr + 11#64,1)) := by
  change event base 9 ((t.regs.get? .x12).map (fun p => (p + 11#64,1))) = _
  rw [pointer]
  rfl

theorem observe11 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 11 t = event base 11 (some (ptr,8)) := by
  change event base 11 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe16 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x17 = some ptr) :
    siteObservation base 16 t = event base 16 (some (ptr,1)) := by
  change event base 16 ((t.regs.get? .x17).map (fun p => (p + 0#64,1))) = _
  rw [pointer]
  simp

theorem observe18 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x16 = some ptr) :
    siteObservation base 18 t = event base 18 (some (ptr,1)) := by
  change event base 18 ((t.regs.get? .x16).map (fun p => (p + 0#64,1))) = _
  rw [pointer]
  simp

end Libp2p.KeyProto.RISCV64
