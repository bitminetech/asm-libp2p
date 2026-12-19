import Proofs.ConnTeardownBuffers

namespace Libp2p.ConnTeardown


/-- A word map with a separate validity map. No claim is made about
    initial scratch bytes or about slots not written on this path. -/
def Tracked (a : Args) (frame : Word) (m n : Arm64.Memory) (w : Nat → Option Word) :=
  Untouched a m n ∧ ∀ j v, w j = some v →
    56 ≤ j ∧ j < 240 ∧ j % 8 = 0 ∧ n.read64 (frame+word j) = v
def emptyWords : Nat → Option Word := fun _ => none
def updateWord (w : Nat → Option Word) (j : Nat) (v : Word) :=
  fun k => if k = j then some v else w k

variable {a : Args} {f : Word} {m n o : Arm64.Memory} {w : Nat → Option Word}

theorem Tracked.start (a : Args) (f : Word) (m : Arm64.Memory) :
    Tracked a f m m emptyWords := ⟨fun _ _ => rfl,fun _ _ eq => by cases eq⟩

theorem Tracked.read (h : Tracked a f m n w) (j : Nat) (v : Word) (eq : w j = some v) :
    n.read64 (f+word j) = v := (h.2 j v eq).2.2.2

theorem Tracked.move (h : Tracked a f m n w) (eq : o = n) :
    Tracked a f m o w := eq.symm ▸ h

theorem Tracked.change (h : Tracked a f m n w) (g : Nat → Option Word)
    (same : ∀ j v, g j = some v → w j = some v) :
    Tracked a f m n g := ⟨h.1,fun j v eq => h.2 j v (same j v eq)⟩

end Libp2p.ConnTeardown
