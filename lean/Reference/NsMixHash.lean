import UpstreamSHA.Reference.SHA256
import EthLib.Networking.Noise

namespace Libp2p.NsMixHash
open EthLib.Networking.Noise

abbrev Block := Vector UInt8 32
abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

def payload (key : Block) (data : ByteArray) := EthLib.Base.packBytes key ++ data

def reference (key : Block) (data : ByteArray) : Block :=
  (mixHash { initializeSymmetric with hash := ⟨key⟩ } data).hash.bytes

def message (key : Block) (data : ByteArray) : Crypto.Reference.ByteList :=
  ⟨65592, 24, payload key data⟩

def blockAt (read : Word → BitVec 8) (base : Word) : Block :=
  Vector.ofFn fun i => UInt8.ofBitVec (read (base + word i.val))

def dataAt (read : Word → BitVec 8) (p : Word) (n : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin n => UInt8.ofBitVec (read (p + word (56+i.val)))⟩

def OutputMatches (read : Word → BitVec 8) (out : Word) (key : Block) (data : ByteArray) : Prop :=
  ∀ i : Fin 32, read (out + word i.val) = (reference key data)[i.val].toBitVec

def ReferenceConformance : Prop :=
  ∀ (state : SymmetricState) (data : ByteArray), data.size ≤ 65536 →
    mixHash state data = { state with hash := ⟨reference state.hash.bytes data⟩ } ∧
    Crypto.Reference.sha256 (message state.hash.bytes data) = (0, reference state.hash.bytes data) ∧
    EthLib.Base.packBytes (reference state.hash.bytes data) =
      EthLib.Cryptography.Hash.Sha256.Spec.hash (payload state.hash.bytes data)

end Libp2p.NsMixHash
