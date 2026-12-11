import Proofs.PeerConnsRISCV64Path

namespace Libp2p.PeerConns.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem observe_quiet (base : Address) (i : Fin 18) (t : Machine)
    (noData : i.val ∉ [0, 1, 2, 7, 9, 15]) :
    siteObservation base i t = event base i := by
  obtain ⟨n, fit⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at noData
  have choices : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 16 ∨ n = 17 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 0 t = event base 0 (some (ptr + 1296#64,8)) := by
  change event base 0 ((t.regs.get? .x10).map (fun p => (p + 1296#64,8))) = _
  rw [pointer]
  rfl

theorem observe1 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x10 = some ptr) :
    siteObservation base 1 t = event base 1 (some (ptr + 1304#64,8)) := by
  change event base 1 ((t.regs.get? .x10).map (fun p => (p + 1304#64,8))) = _
  rw [pointer]
  rfl

theorem observe2 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x11 = some ptr) :
    siteObservation base 2 t = event base 2 (some (ptr,8)) := by
  change event base 2 ((t.regs.get? .x11).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

theorem observe7 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x5 = some ptr) :
    siteObservation base 7 t = event base 7 (some (ptr + 4#64,4)) := by
  change event base 7 ((t.regs.get? .x5).map (fun p => (p + 4#64,4))) = _
  rw [pointer]
  rfl

theorem observe9 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x5 = some ptr) :
    siteObservation base 9 t = event base 9 (some (ptr + 16#64,8)) := by
  change event base 9 ((t.regs.get? .x5).map (fun p => (p + 16#64,8))) = _
  rw [pointer]
  rfl

theorem observe15 (base ptr : Address) (t : Machine) (pointer : t.regs.get? .x12 = some ptr) :
    siteObservation base 15 t = event base 15 (some (ptr,8)) := by
  change event base 15 ((t.regs.get? .x12).map (fun p => (p + 0#64,8))) = _
  rw [pointer]
  simp

end Libp2p.PeerConns.RISCV64
