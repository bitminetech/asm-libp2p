import Lean

namespace Libp2p.NoiseOut

/-- The connection record's output interval is independent of the requested length. -/
def capacity : Nat := 768

def connectionExtent : Nat := 1680

def flagsOffset : Nat := 8
def usedOffset : Nat := 152
def payloadOffset : Nat := 160
def rawOffset : Nat := 1624

structure Lengths where
  used : Nat
  raw : Nat

structure Valid (lengths : Lengths) : Prop where
  usedWithin : lengths.used ≤ capacity
  rawWithin : lengths.raw ≤ lengths.used

inductive Reservation where
  | full
  | reserved (offset : Nat) (lengths : Lengths)

def reserve (lengths : Lengths) (transport : Bool) (requested : Nat) : Reservation :=
  if lengths.used + requested ≤ capacity then
    let used := lengths.used + requested
    .reserved lengths.used ⟨used, if transport then lengths.raw else used⟩
  else .full

theorem offsetAndLength (l : Lengths) (transport : Bool) (n : Nat)
    (valid : Valid l) (fits : n ≤ capacity - l.used) :
    ∃ (next : Lengths), reserve l transport n = .reserved l.used next ∧
      Valid next ∧ next.used = l.used + n ∧ payloadOffset + next.used ≤ connectionExtent := by
  have bound := valid.usedWithin
  have sum : l.used + n ≤ capacity := by omega
  have raw := valid.rawWithin
  refine ⟨⟨l.used + n, if transport then l.raw else l.used + n⟩, ?_, ⟨sum, ?_⟩, rfl, ?_⟩
  · simp [reserve, sum]
  · change (if transport then l.raw else l.used + n) ≤ l.used + n
    split <;> omega
  · simp [payloadOffset, connectionExtent, capacity] at *
    omega

theorem shortage (l : Lengths) (transport : Bool) (n : Nat)
    (valid : Valid l) (short : capacity - l.used < n) :
    reserve l transport n = .full := by
  have bound := valid.usedWithin
  have excess : ¬ l.used + n ≤ capacity := by omega
  simp [reserve, excess]

end Libp2p.NoiseOut
