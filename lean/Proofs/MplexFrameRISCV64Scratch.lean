import Proofs.MplexFrameRISCV64Enter
noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem Slots.retain (h : Slots c s m)
    (unchanged : ∀ j : Nat, 8 ≤ j → (j < 40 ∨ j = 56) → j % 8 = 0 →
      n.read64 (c.frame+word j) = m.read64 (c.frame+word j)) : Slots c s n := by
  constructor
  · exact (unchanged 8 (by decide) (by decide) (by decide)).trans h.link
  · exact (unchanged 16 (by decide) (by decide) (by decide)).trans h.state
  · exact (unchanged 24 (by decide) (by decide) (by decide)).trans h.actions
  · exact (unchanged 32 (by decide) (by decide) (by decide)).trans h.time
  · exact (unchanged 56 (by decide) (by decide) (by decide)).trans h.input

theorem Slots.scratch (e : Boundary c p s) (h : Slots c s m) (k : Nat) (lo : 40 ≤ k ∧ k ≠ 56) (hi : k < 256)
    (al : k % 8 = 0) (v : Word) : Slots c s (m.write64 (c.frame+word k) v) := by
  apply h.retain
  intro j l u a
  apply savedWord e _ _ _ _ ⟨k,by omega,hi,al,rfl⟩ ⟨j,l,by omega,a,rfl⟩
  intro bad
  have same : word k = word j := by simpa using bad
  have eq := congrArg BitVec.toNat same
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at eq
  omega

theorem Same.advance (h : Same c p s t) (base : Word) (i : Fin 188) (reg : Register)
    (v : RegisterType reg) : Same c p s (advanceRegister base i t reg v) :=
  fun y hy outside => h y hy outside


end Libp2p.MplexFrame.RISCV64
