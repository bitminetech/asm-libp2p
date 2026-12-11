import Init.Data.BitVec

namespace Libp2p.ActionShrink

structure Fields where
  requested : BitVec 64
  size : BitVec 64
  count : BitVec 64

structure Result where
  size : BitVec 64
  count : BitVec 64

def reference (fields : Fields) : Result :=
  ⟨fields.requested, fields.count - fields.size + fields.requested⟩

def InBytes (address base : BitVec 64) (size : Nat) : Prop :=
  ∃ i : Fin size, address = base + BitVec.ofNat 64 i.val

def SendSize (size : Nat) : Prop := 32 ≤ size ∧ size % 8 = 0

/-- The action follows the used prefix of a list with a 24-byte header. -/
def ListLayout (f : Fields) (prefixBytes capacity : Nat) : Prop :=
  prefixBytes % 8 = 0 ∧ SendSize f.size.toNat ∧
  f.count.toNat = prefixBytes + f.size.toNat ∧
  f.count.toNat ≤ capacity ∧ f.requested.toNat ≤ f.size.toNat ∧
  (f.requested = 0 ∨ SendSize f.requested.toNat)

def LayoutAfter (f : Fields) (prefixBytes capacity : Nat) : Prop :=
  let result := reference f
  result.count.toNat = prefixBytes + result.size.toNat ∧
  result.count.toNat ≤ capacity ∧ result.count.toNat % 8 = 0 ∧
  ((f.requested = 0 ∧ result.count.toNat = prefixBytes) ∨
    (SendSize result.size.toNat ∧ 24 + result.count.toNat =
      (24 + prefixBytes) + result.size.toNat))

/-- The caller borrows the size and count words of the same allocated list. -/
def ListPlacement (f : Fields) (action count : BitVec 64) : Prop :=
  ∃ base : BitVec 64, ∃ prefixBytes capacity : Nat,
    base.toNat % 8 = 0 ∧ base.toNat + 24 + capacity ≤ 2^64 ∧
    count = base + 16 ∧ action = base + BitVec.ofNat 64 (24 + prefixBytes) ∧
    ListLayout f prefixBytes capacity

end Libp2p.ActionShrink
