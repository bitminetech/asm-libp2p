import EthLib.Networking.Libp2p.Yamux

namespace Libp2p.YamuxHeader

open EthLib.Networking.Libp2p

/-- The header prefix, including type bytes outside the four defined kinds.
The assembly helper accepts arbitrary words and writes their low bits. -/
def encode (kind : UInt8) (flags : UInt16) (streamId length : UInt32) : List UInt8 :=
  [0, kind] ++ (EthLib.Base.ByteOrder.toBE 2 flags.toNat).toList ++
    (EthLib.Base.ByteOrder.toBE 4 streamId.toNat).toList ++
    (EthLib.Base.ByteOrder.toBE 4 length.toNat).toList

def fromWords (kind flags streamId length : UInt64) : List UInt8 :=
  encode (UInt8.ofNat kind.toNat) (UInt16.ofNat flags.toNat)
    (UInt32.ofNat streamId.toNat) (UInt32.ofNat length.toNat)

/-- EthLib specifies complete frames; this is exactly their header prefix. -/
theorem frame_encode (frame : Yamux.Frame) :
    Yamux.encode frame =
      encode frame.kind.toUInt8 frame.flags frame.streamId frame.length ++ frame.data.data.toList := by
  simp only [Yamux.encode, encode, List.append_assoc]

theorem length_eq (kind : UInt8) (flags : UInt16) (streamId length : UInt32) :
    (encode kind flags streamId length).length = 12 := by
  simp [encode]

end Libp2p.YamuxHeader
