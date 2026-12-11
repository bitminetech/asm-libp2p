import Reference.Copy

namespace Libp2p.Copy

def put (memory : Memory) (address : Nat) (byte : Byte) : Memory :=
  fun p => if p = address then byte else memory p

def loop (source destination : Nat) : Nat → Nat → Memory → Memory
  | _, 0, memory => memory
  | index, left + 1, memory =>
      loop source destination (index + 1) left
        (put memory (destination + index) (memory (source + index)))

end Libp2p.Copy

namespace Libp2p.Copy

inductive Direction where
  | read
  | write
  deriving DecidableEq

structure Access where
  direction : Direction
  address : Nat
  width : Nat
  deriving DecidableEq

/-- Consecutive chunks of the chosen width, each read completely before it is written. -/
def chunkTrace (source destination index chunk : Nat) : Nat → List Access
  | 0 => []
  | left + 1 =>
    ⟨.read, source + index, chunk⟩ ::
    ⟨.write, destination + index, chunk⟩ ::
    chunkTrace source destination (index + chunk) chunk left

def chunkLoop (source destination index chunk : Nat) : Nat → Memory → Memory
  | 0, memory => memory
  | left + 1, memory =>
      chunkLoop source destination (index + chunk) chunk left
        (reference memory (source + index) (destination + index) chunk)

end Libp2p.Copy

namespace Libp2p.Copy

abbrev Word := BitVec 64

def machineRoom (offset count extent : Word) : Bool :=
  decide (offset.toNat ≤ extent.toNat) && decide (count.toNat ≤ (extent - offset).toNat)

def machineForwardSafe (sourceOffset destinationOffset count : Word) : Bool :=
  decide (destinationOffset.toNat ≤ sourceOffset.toNat) ||
    decide (count.toNat ≤ (destinationOffset - sourceOffset).toNat)

end Libp2p.Copy
