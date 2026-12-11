import Init.Data.BitVec

namespace Libp2p.WakeAt

/-- Absolute millisecond deadlines are public unsigned words. -/
def deadline (current proposed : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (min current.toNat proposed.toNat)

def InWord (address base : BitVec 64) : Prop :=
  ∃ i : Fin 8, address = base + BitVec.ofNat 64 i.val

end Libp2p.WakeAt
