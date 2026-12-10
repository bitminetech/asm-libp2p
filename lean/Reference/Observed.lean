import Multiformats.Multiaddr.Binary

set_option autoImplicit false

namespace Libp2p.Observed

open Multiformats

def ipProto (ipv6 : Bool) : Protocol := if ipv6 then .ip6 else .ip4

def portProto (quic : Bool) : Protocol := if quic then .udp else .tcp

def ipWidth (ipv6 : Bool) : Nat := if ipv6 then 16 else 4

def portBytes (port : UInt16) : List Nat :=
  [(port >>> 8).toUInt8.toNat, port.toUInt8.toNat]

private theorem mappedBytes (bytes : List UInt8) :
    ∀ b ∈ bytes.map UInt8.toNat, b < 256 := by
  intro b hb
  obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hb
  exact byte.toBitVec.isLt

private def ipFrame (ipv6 : Bool) (ip : List UInt8) (width : ip.length = ipWidth ipv6) :
    ComponentWire.Frame :=
  ⟨ipProto ipv6, ip.map UInt8.toNat, by
    refine ⟨mappedBytes ip, ?_, ?_⟩ <;>
      cases ipv6 <;> simp [width, ipWidth, ipProto, Protocol.fixedBytes?, Protocol.declaredBits?, maxComponentBytes]⟩

private def portFrame (quic : Bool) (port : UInt16) : ComponentWire.Frame :=
  ⟨portProto quic, portBytes port, by
    refine ⟨mappedBytes [(port >>> 8).toUInt8, port.toUInt8], ?_, ?_⟩ <;>
      cases quic <;> simp [portBytes, portProto, Protocol.fixedBytes?, Protocol.declaredBits?, maxComponentBytes]⟩

private def quicFrame : ComponentWire.Frame := ⟨.«quic-v1», [], by decide⟩

private def fields (ipv6 quic : Bool) (ip : List UInt8) (port : UInt16)
    (width : ip.length = ipWidth ipv6) : List ComponentWire.Frame :=
  [ipFrame ipv6 ip width, portFrame quic port] ++ if quic then [quicFrame] else []

private theorem protocolTags :
    Wire.encodeNat 4 = [4] ∧ Wire.encodeNat 6 = [6] ∧ Wire.encodeNat 41 = [41] ∧
    Wire.encodeNat 273 = [145, 2] ∧ Wire.encodeNat 461 = [205, 3] := by decide +kernel

private theorem valid (ipv6 quic : Bool) (ip : List UInt8) (port : UInt16)
    (width : ip.length = ipWidth ipv6) :
    Multiaddr.acceptFrames (fields ipv6 quic ip port width) = true := by
  cases ipv6 <;> cases quic <;>
    simp [Multiaddr.acceptFrames, fields, Multiaddr.validFrame, Multiaddr.validOrder,
      ipFrame, portFrame, quicFrame, ipProto, portProto, ComponentWire.encodedLength,
      Protocol.fixedBytes?, Protocol.declaredBits?, Protocol.toCode, protocolTags.1,
      protocolTags.2.1, protocolTags.2.2.1, protocolTags.2.2.2.1, protocolTags.2.2.2.2, portBytes, width, ipWidth,
      maxAddressBytes] <;> decide

/-- Canonical reference address corresponding to the leaf's three ABI inputs. -/
def address (ipv6 quic : Bool) (ip : List UInt8) (port : UInt16)
    (width : ip.length = ipWidth ipv6) : Multiaddr :=
  ⟨⟨fields ipv6 quic ip port width, valid ipv6 quic ip port width⟩⟩

/-- The endian and field layout used by the assembly leaf. -/
def wire (ipv6 quic : Bool) (ip : List UInt8) (port : UInt16) : List Nat :=
  (if ipv6 then [41] else [4]) ++ ip.map UInt8.toNat ++
    (if quic then [145, 2] else [6]) ++ portBytes port ++
    (if quic then [205, 3] else [])

theorem wire_eq_toBytes (ipv6 quic : Bool) (ip : List UInt8) (port : UInt16)
    (width : ip.length = ipWidth ipv6) :
    wire ipv6 quic ip port = Multiaddr.toBytes (address ipv6 quic ip port width) := by
  cases ipv6 <;> cases quic <;>
    simp [wire, address, Multiaddr.toBytes, Multiaddr.encode, SequenceWire.encode,
      SequenceWire.encodeFrames, fields, ipFrame, portFrame, quicFrame, ipProto, portProto,
      ComponentWire.encode, ComponentWire.encodeValue, Protocol.fixedBytes?, Protocol.declaredBits?, Protocol.toCode, protocolTags.1,
      protocolTags.2.1, protocolTags.2.2.1, protocolTags.2.2.2.1, protocolTags.2.2.2.2, List.append_assoc]

end Libp2p.Observed
