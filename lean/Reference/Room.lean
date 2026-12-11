import Init.Data.BitVec

namespace Libp2p.Room

structure Sizing where
  size : BitVec 64
  count : BitVec 64
  reserve : BitVec 64

def headerBytes : Nat := 24

def reference (input : Sizing) : BitVec 64 :=
  BitVec.ofNat 64 (input.size.toNat - (headerBytes + input.count.toNat + input.reserve.toNat))

def saturatingSub (x y : BitVec 64) : BitVec 64 :=
  if x < y then 0 else x - y

def InBytes (address base : BitVec 64) (length : Nat) : Prop :=
  ∃ i : Fin length, address = base + BitVec.ofNat 64 i.val

end Libp2p.Room
