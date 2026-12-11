import Requirements.ShellAddressRISCV64

namespace Libp2p.ShellAddress.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte patchByte_commute applyPeerWrites view_patch_peer put_patch_commute address_offset)
open ShellSockaddr.RISCV64 (patchWidth patch_outside)

theorem stable_patch {p : Placement} {s t : Machine} (stable : Stable p s t)
    (n : Nat) (a : Address) (v : BitVec (8 * n)) (allowed : ∀ i < n, p.ordinary (a + BitVec.ofNat 64 i)) :
    Stable p s (patchWidth n t a v) := by
  unfold patchWidth
  have fold (indices : List Nat) (inside : ∀ i ∈ indices, i < n) (u : Machine) (kept : Stable p s u) :
      Stable p s (indices.foldl (fun m i => patchByte m (a + BitVec.ofNat 64 i) ((v >>> (8 * i)).setWidth 8)) u) := by
    induction indices generalizing u with
    | nil => exact kept
    | cons i tail ih =>
      apply ih (fun j member => inside j (by simp [member]))
      exact ⟨⟨kept.1.registers, kept.1.tags, kept.1.effects, kept.1.cycles, kept.1.choices⟩, kept.2.trans (RAMFrame.insert (allowed i (inside i (by simp))) _)⟩
  exact fold (List.range n) (fun i member => List.mem_range.mp member) t stable

def MemoryFrame (p : Placement) (output : Address) (s t : Machine) : Prop :=
  ∀ a, ¬ Output p output a → t.mem[a.toNat]? = s.mem[a.toNat]?

theorem frame_patch {p : Placement} {s t : Machine} {output : Address} (h : MemoryFrame p output s t)
    (n : Nat) (a : Address) (v : BitVec (8 * n)) (owned : ∀ i < n, Output p output (a + BitVec.ofNat 64 i)) :
    MemoryFrame p output s (patchWidth n t a v) := by
  intro other outside
  rw [patch_outside t n a other v (fun i hi eq => outside (eq ▸ owned i hi))]
  exact h other outside

end Libp2p.ShellAddress.RISCV64
