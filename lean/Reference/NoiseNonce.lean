import EthLib.Networking.Noise

namespace Libp2p.NoiseNonce

/-- The twelve logical nonce bytes are the pinned upstream Noise nonce. -/
abbrev nonce := EthLib.Networking.Noise.cipherNonce

/-- The fixed-size ABI appends four zero padding bytes and returns status zero. -/
def reference (counter : UInt64) : Vector UInt8 16 × UInt64 :=
  ((nonce counter) ++ Vector.replicate 4 (0 : UInt8), 0)

end Libp2p.NoiseNonce
