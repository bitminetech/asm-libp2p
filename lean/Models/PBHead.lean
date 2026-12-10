import Models.PBVarint

namespace Libp2p.PBHead

/-- Shifting reserves the low three bits. Adding the wire type then sets bit one. -/
def callerKey (rawField : BitVec 64) : BitVec 64 :=
  (rawField <<< 3) + 2

end Libp2p.PBHead
