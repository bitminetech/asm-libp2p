import Proofs.OnOpenStreamAllocation
import Proofs.OnOpenStreamARM64Memory
namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem packet (st : Stable (Rest s q) (spilled s) m) (v : Word)
    (j : Nat) (hj : j+8 ≤ 88) :
    Stable (Rest s q) (spilled s) (Memory.write64 m (frame s+word (40+j)) v) := by
  apply Stable.word st
  intro x h
  apply Or.inl
  rw [show frame s+word (40+j) = frame s+40+word j by simp [word, BitVec.ofNat_add, BitVec.add_assoc]] at h
  exact subrange j hj h


theorem savedSafe (s : State) (q : Request) : Stable (Rest s q) (spilled s) (saved s) :=
  packet (Stable.refl _ _) 6 0 (by decide)

end Libp2p.OnOpenStream.ARM64
