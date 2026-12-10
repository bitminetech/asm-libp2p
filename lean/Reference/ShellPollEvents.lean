import Init.Data.BitVec.Lemmas
import Init.Omega

namespace Libp2p.ShellPollEvents

inductive Layout where
  | posix
  | windows
  deriving DecidableEq

def Layout.shift : Layout → Nat
  | .posix => 3
  | .windows => 4

def Layout.stride (layout : Layout) : Nat :=
  2 ^ layout.shift

def Layout.reventsOffset : Layout → Nat
  | .posix => 6
  | .windows => 10

def offset (layout : Layout) (index : Nat) : Nat :=
  index * layout.stride + layout.reventsOffset

def address (layout : Layout) (array index : BitVec 64) : BitVec 64 :=
  (array + (index <<< layout.shift)) + BitVec.ofNat 64 layout.reventsOffset

def output (field : BitVec 16) : BitVec 64 :=
  field.setWidth 64

def reference (field : BitVec 16) : BitVec 64 × BitVec 64 :=
  (0, output field)

structure ArrayExtent (layout : Layout) (array index : BitVec 64) : Prop where
  bounded : ∃ count : Nat, index.toNat < count ∧ array.toNat + count * layout.stride ≤ 2 ^ 64
  aligned : array.toNat % 8 = 0

def ArrayBorrow (layout : Layout) (array index result : BitVec 64)
    (readableByte : BitVec 64 → Prop) : Prop :=
  array.toNat % 8 = 0 ∧
  ∃ count : Nat, index.toNat < count ∧ array.toNat + count * layout.stride ≤ 2 ^ 64 ∧
    ∀ i < count * layout.stride,
      readableByte (array + BitVec.ofNat 64 i) ∧
      ∀ j : Fin 8, array + BitVec.ofNat 64 i ≠ result + BitVec.ofNat 64 j.val

theorem ArrayBorrow.extent {layout array index result readableByte}
    (borrow : ArrayBorrow layout array index result readableByte) :
    ArrayExtent layout array index := by
  obtain ⟨aligned, count, inside, fits, _⟩ := borrow
  exact ⟨⟨count, inside, fits⟩, aligned⟩

end Libp2p.ShellPollEvents
