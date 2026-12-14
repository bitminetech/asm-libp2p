namespace Libp2p.Hash

def offsetBasis : BitVec 64 := 0xcbf29ce484222325
def prime : BitVec 64 := 0x100000001b3

/-- Bit-vector multiplication retains exactly the low 64 bits. -/
def mix (accumulator : BitVec 64) (byte : UInt8) : BitVec 64 :=
  (accumulator ^^^ byte.toBitVec.setWidth 64) * prime

/-- The pinned internal FNV-1a-64 algorithm consumes each byte in order. -/
def digest (bytes : List UInt8) : BitVec 64 :=
  bytes.foldl mix offsetBasis

@[simp] theorem digest_empty : digest [] = offsetBasis := rfl

end Libp2p.Hash
