import Proofs.PeerIdRISCV64Path

namespace Libp2p.PeerId.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 26) (t : Machine)
    (noData : i.val ∉ [0, 1, 3, 5, 7, 9, 11, 12, 14, 19, 21]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 13 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 20 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

theorem observe3 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 3 t = event base 3 (some (ptr + 8#64,1)) := by
  change event base 3 ((t.regs.get? .x12).map (fun p => (p + 8#64,1))) = _
  rw [pointer]
  rfl

theorem observe5 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 5 t = event base 5 (some (ptr + 9#64,1)) := by
  change event base 5 ((t.regs.get? .x12).map (fun p => (p + 9#64,1))) = _
  rw [pointer]
  rfl

theorem observe7 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 7 t = event base 7 (some (ptr + 10#64,1)) := by
  change event base 7 ((t.regs.get? .x12).map (fun p => (p + 10#64,1))) = _
  rw [pointer]
  rfl

theorem observe9 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 9 t = event base 9 (some (ptr + 11#64,1)) := by
  change event base 9 ((t.regs.get? .x12).map (fun p => (p + 11#64,1))) = _
  rw [pointer]
  rfl

theorem observe11 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 11 t = event base 11 (some (ptr + 12#64,1)) := by
  change event base 11 ((t.regs.get? .x12).map (fun p => (p + 12#64,1))) = _
  rw [pointer]
  rfl

theorem observe12 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 12 t = event base 12 (some (ptr + 13#64,1)) := by
  change event base 12 ((t.regs.get? .x12).map (fun p => (p + 13#64,1))) = _
  rw [pointer]
  rfl

theorem observe14 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 14 t = event base 14 (some (ptr,8)) := by
  change event base 14 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe19 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x17 = some ptr) :
    siteObservation base 19 t = event base 19 (some (ptr,1)) := by
  change event base 19 ((t.regs.get? .x17).map (fun p => (p + 0#64,1))) = _
  rw [pointer]
  simp

theorem observe21 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x16 = some ptr) :
    siteObservation base 21 t = event base 21 (some (ptr,1)) := by
  change event base 21 ((t.regs.get? .x16).map (fun p => (p + 0#64,1))) = _
  rw [pointer]
  simp

end Libp2p.PeerId.RISCV64
