import Proofs.QOpenedARM64Ranges
namespace Libp2p.QOpened.ARM64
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

theorem stableOf {P : Word → Prop} (perm : ∀ x, n.perm x = m.perm x)
    (rd : ∀ x k, m.canRead x k = true → n.canRead x k = true)
    (outside : ∀ x, ¬P x → n.cells x = m.cells x) : Stable P m n := by
  have perms (f : Option Perm → Bool) (p : Word) (j : Nat) :
      n.allPerm f p j = m.allPerm f p j := by
    induction j generalizing p with
    | zero => rfl
    | succ j ih => simp only [Memory.allPerm,perm,ih]
  exact ⟨perm,rd,fun x k => by simp only [Memory.canWrite,perms],outside⟩

end Libp2p.QOpened.ARM64
