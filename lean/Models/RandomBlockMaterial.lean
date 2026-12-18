import Models.RandomBlockPack

namespace Libp2p.RandomBlock
open Arm64

/-- A ByteList header followed by the entry key and little-endian counter. -/
def lane (source : Memory) (drbg : Word) : Nat → Word
  | 0 => 64
  | 1 => 24
  | 2 => 40
  | n+3 => source.read64 (drbg + word (8*n))

def fill (v : Nat → Word) (p : Word) (m : Memory) : Nat → Memory
  | 0 => m
  | n+1 => (fill v p m n).write64 (p + word (8*n)) (v n)

def Off (addr : Word) (n : Nat) (a : Word) := n ≤ (a - addr).toNat

structure Unchanged (m t : Memory) (p : Word) (bytes : Nat) : Prop where
  frame : ∀ a, Off p bytes a → t.cells a = m.cells a
  write : ∀ a n, t.canWrite a n = m.canWrite a n
  read : ∀ a n, m.canRead a n = true → t.canRead a n = true

end Libp2p.RandomBlock
