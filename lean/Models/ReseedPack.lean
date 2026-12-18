import Reference.Reseed
import Arm64.Trusted.ISA.Memory

namespace Libp2p.Reseed

open Arm64

def material (m : Memory) (key entropy : Word) :=
  message (blockAt m.read8 key) (blockAt m.read8 entropy)

structure Packed (before after : Memory) (p key entropy : Word) : Prop where
  total : after.read64 p = 88
  start : after.read64 (p + 8) = 24
  count : after.read64 (p + 16) = 64
  previous : ∀ i : Fin 4, after.read64 (p + word (24 + 8*i.val)) = before.read64 (key + word (8*i.val))
  fresh : ∀ i : Fin 4, after.read64 (p + word (56 + 8*i.val)) = before.read64 (entropy + word (8*i.val))

end Libp2p.Reseed
