import UpstreamSHA.Reference.SHA256

namespace Libp2p.Reseed

abbrev Block := Vector UInt8 32
abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

def payload (key entropy : Block) : ByteArray := ⟨(key ++ entropy).toArray⟩

def reference (key entropy : Block) : Block :=
  EthLib.Cryptography.Hash.Sha256.hash32 (payload key entropy)

def message (key entropy : Block) : Crypto.Reference.ByteList :=
  ⟨88, 24, payload key entropy⟩

def blockAt (read : Word → BitVec 8) (base : Word) : Block :=
  Vector.ofFn fun i => UInt8.ofBitVec (read (base + word i.val))

def OutputMatches (read : Word → BitVec 8) (out : Word) (key entropy : Block) : Prop :=
  ∀ i : Fin 32, read (out + word i.val) = (reference key entropy)[i.val].toBitVec

def ReferenceConformance : Prop :=
  ∀ key entropy, Crypto.Reference.sha256 (message key entropy) = (0, reference key entropy) ∧
    EthLib.Base.packBytes (reference key entropy) =
      EthLib.Cryptography.Hash.Sha256.Spec.hash (payload key entropy)

end Libp2p.Reseed
