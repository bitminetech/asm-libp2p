import Reference.RandomBlock
import Arm64.Trusted.ISA.Memory

namespace Libp2p.RandomBlock
open Arm64

def material (m : Memory) (drbg : Word) :=
  message (seedAt m.read8 drbg)

structure Packed (before after : Memory) (p drbg : Word) : Prop where
  total : after.read64 p = 64
  start : after.read64 (p + 8) = 24
  count : after.read64 (p + 16) = 40
  seed : ∀ i : Fin 5, after.read64 (p + word (24 + 8*i.val)) = before.read64 (drbg + word (8*i.val))

end Libp2p.RandomBlock
