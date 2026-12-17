import Proofs.SortScoreARM64Flow
namespace Libp2p.SortScore.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

variable {xs : List Peer} {i j : Nat} {x y : Peer}


theorem scaled (p : Word) (i : Nat) : p + (word i <<< 2) = cell p i := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  exact congrArg (p + ·) (indexOffset i)

theorem scoreAt (p : Word) (x : Peer) :
    x.setWidth 64 * 184#64 + (p+160#64) = field p x := by
  rw [← BitVec.add_assoc]
  exact fieldOffset x p

theorem prevCell (j : Nat) : word (j+1) - 1#64 = word j := by
  rw [succWord]
  exact BitVec.add_sub_cancel _ _

theorem nonzero (j : Nat) (h : j+1 ≤ 65536) : word (j+1) ≠ 0#64 :=
  by
    have pos : (0#64) < word (j+1) := word_lt (by omega : 0 < j+1) h
    intro eq
    rw [eq] at pos
    exact (by decide : ¬(0#64 < 0#64)) pos

theorem inc (i : Nat) : word i + 1#64 = word (i+1) := (succWord i).symm


theorem priorIndex (j : Nat) : word (j+1) + 18446744073709551615#64 = word j := by
  rw [succWord,BitVec.add_assoc,show (1 : Word) + 18446744073709551615#64 = 0#64 by decide,BitVec.add_zero]

theorem fieldSum (x : Peer) (p : Word) :
    x.setWidth 64 * 184#64 + p + 160#64 = field p x := fieldOffset x p

end Libp2p.SortScore.ARM64
