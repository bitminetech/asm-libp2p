import Reference.NoiseNonce

namespace Libp2p.NoiseNonce

/-- The two naturally aligned words written by the leaf. -/
def lowWord (counter : BitVec 64) : BitVec 64 := counter <<< 32

def highWord (counter : BitVec 64) : BitVec 64 := counter >>> 32

def wordBytes (word : BitVec 64) : Vector UInt8 8 :=
  Vector.ofFn fun i => UInt8.ofBitVec ((word >>> (8 * i.val)).setWidth 8)

end Libp2p.NoiseNonce
