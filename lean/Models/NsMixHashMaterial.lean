import Models.NsMixHashPack

namespace Libp2p.NsMixHash
open Arm64

def lane (source : Memory) (key : Word) (n : Nat) :=
  source.read64 (key + word (8*n))

def fill (v : Nat → Word) (p : Word) (m : Memory) : Nat → Memory
  | 0 => m
  | n+1 => (fill v p m n).write64 (p + word (8*n)) (v n)

def Off (addr : Word) (n : Nat) (a : Word) := n ≤ (a - addr).toNat

structure Unchanged (m t : Memory) (p : Word) (bytes : Nat) : Prop where
  frame : ∀ a, Off p bytes a → t.cells a = m.cells a
  write : ∀ a n, t.canWrite a n = m.canWrite a n
  read : ∀ a n, m.canRead a n = true → t.canRead a n = true

end Libp2p.NsMixHash
