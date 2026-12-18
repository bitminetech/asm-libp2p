import Reference.NsMixHash
import Arm64.Trusted.ISA.Memory

namespace Libp2p.NsMixHash
open Arm64

def lengthAt (m : Memory) (p : Word) := (m.read64 (p + 16)).toNat - 32

def data (m : Memory) (p : Word) := dataAt m.read8 p (lengthAt m p)

def material (m : Memory) (key transcript : Word) :=
  message (blockAt m.read8 key) (data m transcript)

structure Header (m : Memory) (p : Word) : Prop where
  total : m.read64 p = 65592
  start : m.read64 (p + 8) = 24
  count : m.read64 (p + 16) = word (32 + lengthAt m p)
  bound : lengthAt m p ≤ 65536

structure Packed (before after : Memory) (p key transcript : Word) : Prop where
  total : after.read64 p = 65592
  start : after.read64 (p + 8) = 24
  count : after.read64 (p + 16) = word (32 + lengthAt before transcript)
  bound : lengthAt before transcript ≤ 65536
  previous : ∀ i : Fin 4, after.read64 (p + word (24 + 8*i.val)) = before.read64 (key + word (8*i.val))
  fresh : ∀ i : Nat, 56 ≤ i → i < 65592 → after.read8 (p + word i) = before.read8 (transcript + word i)

end Libp2p.NsMixHash
