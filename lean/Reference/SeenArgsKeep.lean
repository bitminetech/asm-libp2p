import Init.Data.BitVec

namespace Libp2p.SeenArgsKeep

structure Header where
  capacity : BitVec 64
  indexOffset : BitVec 64

structure Result where
  indexOffset : BitVec 64
  slots : BitVec 64

def reference (header : Header) : Result :=
  ⟨header.indexOffset, BitVec.ofNat 64 (2 * header.capacity.toNat)⟩

def Capacity (header : Header) (extent : Nat) : Prop :=
  1 ≤ header.capacity.toNat ∧ header.capacity.toNat ≤ 16777216 ∧
  header.indexOffset.toNat % 8 = 0 ∧
  header.indexOffset.toNat + 8 * header.capacity.toNat ≤ extent

def InBytes (address base : BitVec 64) (size : Nat) : Prop :=
  ∃ i : Fin size, address = base + BitVec.ofNat 64 i.val

end Libp2p.SeenArgsKeep
