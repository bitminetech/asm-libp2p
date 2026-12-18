import UpstreamSHA.Reference.SHA256

namespace Libp2p.RandomBlock

abbrev Block := Vector UInt8 32
abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

abbrev Seed := Vector UInt8 40

def payload (seed : Seed) : ByteArray := ⟨seed.toArray⟩

def reference (seed : Seed) : Block :=
  EthLib.Cryptography.Hash.Sha256.hash32 (payload seed)

def message (seed : Seed) : Crypto.Reference.ByteList :=
  ⟨64, 24, payload seed⟩

def seedAt (read : Word → BitVec 8) (base : Word) : Seed :=
  Vector.ofFn fun i => UInt8.ofBitVec (read (base + word i.val))

def successor (count : Word) : Word := count + 1

def OutputMatches (read : Word → BitVec 8) (out : Word) (seed : Seed) : Prop :=
  ∀ i : Fin 32, read (out + word i.val) = (reference seed)[i.val].toBitVec

def ReferenceConformance : Prop :=
  ∀ seed, Crypto.Reference.sha256 (message seed) = (0, reference seed) ∧
    EthLib.Base.packBytes (reference seed) =
      EthLib.Cryptography.Hash.Sha256.Spec.hash (payload seed)

end Libp2p.RandomBlock
