import Proofs.SlotX86_64Steps
import Proofs.SortScoreX86_64Flow
namespace Libp2p.SortScore.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {m n : Mem}

variable {xs : List Peer} {i j : Nat} {x y : Peer}


theorem scaled (p : Word) (i : Nat) : p + word i * 4#64 = cell p i := by
  exact congrArg (p + ·) (indexOffset i)

theorem narrow (x : Peer) : Value.trunc .d (x.setWidth 64) = x.setWidth 64 := by
  rw [Slot.X86_64.trunc_double,Slot.low32,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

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

end Libp2p.SortScore.X86_64
