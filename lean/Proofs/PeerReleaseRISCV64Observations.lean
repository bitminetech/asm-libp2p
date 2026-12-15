import Proofs.PeerReleaseRISCV64Path

namespace Libp2p.PeerRelease.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 10) (t : Machine)
    (noData : i.val ∉ [0, 1, 4]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 0 t = event base 0 (some (ptr,8)) := by
  change event base 0 ((t.regs.get? .x10).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe1 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 1 t = event base 1 (some (ptr + 4#64,4)) := by
  change event base 1 ((t.regs.get? .x12).map (fun p => (p + 4#64,4))) = _
  rw [pointer]
  rfl

theorem observe4 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 4 t = event base 4 (some (ptr,8)) := by
  change event base 4 ((t.regs.get? .x11).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

end Libp2p.PeerRelease.RISCV64
