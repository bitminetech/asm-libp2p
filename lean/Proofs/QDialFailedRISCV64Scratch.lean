import Proofs.QDialFailedRISCV64Enter
noncomputable section

namespace Libp2p.QDialFailed.RISCV64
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

theorem Same.advance (h : Same c p s t) (base : Word) (i : Fin 35) (reg : Register)
    (v : RegisterType reg) : Same c p s (advanceRegister base i t reg v) :=
  fun y hy outside => h y hy outside


end Libp2p.QDialFailed.RISCV64
