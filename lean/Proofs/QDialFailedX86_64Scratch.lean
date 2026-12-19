import Proofs.QDialFailedX86_64Enter

namespace Libp2p.QDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem Slots.retain (h : Slots c s m)
    (unchanged : ∀ j : Nat, 16 ≤ j → (j < 40 ∨ j = 56) → j % 8 = 0 →
      n.read64 (c.frame+word j) = m.read64 (c.frame+word j)) : Slots c s n := by
  constructor
  · exact (unchanged 16 (by decide) (by decide) (by decide)).trans h.state
  · exact (unchanged 24 (by decide) (by decide) (by decide)).trans h.actions
  · exact (unchanged 32 (by decide) (by decide) (by decide)).trans h.time
  · exact (unchanged 56 (by decide) (by decide) (by decide)).trans h.input


end Libp2p.QDialFailed.X86_64
