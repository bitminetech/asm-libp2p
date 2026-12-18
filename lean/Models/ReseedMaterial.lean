import Models.ReseedPack

namespace Libp2p.Reseed
open Arm64

/-- Contents of the three ByteList header words and the eight data words. -/
def lane (source : Memory) (key entropy : Word) : Nat → Word
  | 0 => 88
  | 1 => 24
  | 2 => 64
  | n+3 => if n < 4 then source.read64 (key + word (8*n))
           else source.read64 (entropy + word (8*(n-4)))

def fill (v : Nat → Word) (p : Word) (m : Memory) : Nat → Memory
  | 0 => m
  | n+1 => (fill v p m n).write64 (p + word (8*n)) (v n)

def Off (addr : Word) (n : Nat) (a : Word) := n ≤ (a - addr).toNat

structure Unchanged (m t : Memory) (p : Word) (bytes : Nat) : Prop where
  frame : ∀ a, Off p bytes a → t.cells a = m.cells a
  write : ∀ a n, t.canWrite a n = m.canWrite a n
  read : ∀ a n, m.canRead a n = true → t.canRead a n = true

end Libp2p.Reseed
