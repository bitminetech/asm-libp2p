import Reference.PeerIdProto
import Arm64.Trusted.ISA.Memory

namespace Libp2p.PeerIdProto
open Arm64

def lengthAt (m : Memory) (p : Word) := (m.read64 (p + 16)).toNat

def data (m : Memory) (p : Word) := dataAt m.read8 p (lengthAt m p)

def material (m : Memory) (transcript : Word) :=
  message (data m transcript)

structure Header (m : Memory) (p : Word) : Prop where
  total : m.read64 p = 152
  start : m.read64 (p + 8) = 24
  count : m.read64 (p + 16) = word (lengthAt m p)
  bound : lengthAt m p ≤ 128

structure Packed (before after : Memory) (p transcript : Word) : Prop where
  total : after.read64 p = 152
  start : after.read64 (p + 8) = 24
  count : after.read64 (p + 16) = word (lengthAt before transcript)
  bound : lengthAt before transcript ≤ 128
  fresh : ∀ i : Nat, 24 ≤ i → i < 152 → after.read8 (p + word i) = before.read8 (transcript + word i)

end Libp2p.PeerIdProto
