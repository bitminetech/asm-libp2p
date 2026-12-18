import UpstreamSHA.Reference.SHA256
import EthLib.Networking.Encoding.Varint

namespace Libp2p.PeerIdProto

open EthLib.Networking.Encoding

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Block := Vector UInt8 32

def digest (data : ByteArray) : Block :=
  EthLib.Cryptography.Hash.Sha256.hash32 data

def message (data : ByteArray) : Crypto.Reference.ByteList := ⟨152, 24, data⟩

def dataAt (read : Word → BitVec 8) (p : Word) (n : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n => UInt8.ofBitVec (read (p + word (24+i.val)))⟩

def reference (data : ByteArray) : List UInt8 :=
  let code : UInt64 := if data.size ≤ 42 then 0 else 0x12
  let body := if data.size ≤ 42 then data else EthLib.Base.packBytes (digest data)
  Varint.encode code ++ Varint.encode (UInt64.ofNat body.size) ++ body.data.toList

def ReferenceConformance : Prop :=
  ∀ data : ByteArray, data.size ≤ 128 →
    reference data =
      (if data.size ≤ 42 then [0, UInt8.ofNat data.size] ++ data.data.toList
       else [0x12, 32] ++ (digest data).toArray.toList) ∧
    Crypto.Reference.sha256 (message data) = (0, digest data) ∧
    EthLib.Base.packBytes (digest data) = EthLib.Cryptography.Hash.Sha256.Spec.hash data

def OutputMatches (read : Word → BitVec 8) (out : Word) (data : ByteArray) : Prop :=
  ∀ i : Nat, ∀ h : i < (reference data).length,
    read (out + word (6+i)) = (reference data)[i].toBitVec

def DigestMatches (read : Word → BitVec 8) (out : Word) (data : ByteArray) : Prop :=
  ∀ i : Fin 32, read (out + word i.val) = (digest data)[i.val].toBitVec

end Libp2p.PeerIdProto
