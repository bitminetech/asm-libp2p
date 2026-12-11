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

namespace Libp2p.Copy

structure WordJob where
  mode : Word
  sourceExtent : Word
  stateExtent : Word
  sourceOffset : Word
  destinationOffset : Word
  count : Word

def WordJob.toJob (job : WordJob) : Job :=
  ⟨job.mode.toNat, job.sourceExtent.toNat, job.stateExtent.toNat,
    job.sourceOffset.toNat, job.destinationOffset.toNat, job.count.toNat⟩

/-- Branch order shared by the three instruction streams. -/
def wordPlan (job : WordJob) (source state : Word) : Nat × Option (Word × Word × Word) :=
  if !machineRoom job.destinationOffset job.count job.stateExtent then (1, none)
  else if job.mode = 0 then
    if machineRoom job.sourceOffset job.count job.sourceExtent then
      (0, some (source + job.sourceOffset, state + job.destinationOffset, job.count))
    else (1, none)
  else if job.mode ≠ 1 ∨ job.sourceExtent ≠ 0 ∨
      !machineForwardSafe job.sourceOffset job.destinationOffset job.count then (2, none)
  else if machineRoom job.sourceOffset job.count job.stateExtent then
    (0, some (state + job.sourceOffset, state + job.destinationOffset, job.count))
  else (1, none)

end Libp2p.Copy

namespace Libp2p.Copy

/-- Wide copies are selected by the ISA's actual-address alignment rule. -/
def wideCount (wide : Bool) (count : Nat) : Nat := if wide then count / 8 else 0

def payloadTrace (wide : Bool) (source destination count : Nat) : List Access :=
  let words := wideCount wide count
  chunkTrace source destination 0 8 words ++
    chunkTrace source destination (8 * words) 1 (count - 8 * words)

def payloadCopy (wide : Bool) (memory : Memory) (source destination count : Nat) : Memory :=
  let words := wideCount wide count
  chunkLoop source destination (8 * words) 1 (count - 8 * words)
    (chunkLoop source destination 0 8 words memory)

end Libp2p.Copy

namespace Libp2p.Copy

abbrev PeerWrite := Nat × Byte

def applyWrites (writes : List PeerWrite) (memory : Memory) : Memory :=
  writes.foldl (fun m write => put m write.1 write.2) memory

def Away (source destination count : Nat) (writes : List PeerWrite) : Prop :=
  ∀ write ∈ writes, ¬Within source count write.1 ∧ ¬Within destination count write.1

/-- A finite peer group before each byte action and another after the last one. -/
inductive ByteInterleaving (source destination : Nat) : Nat → Nat →
    List (List PeerWrite) → Memory → Memory → Prop where
  | done (index : Nat) (writes : List PeerWrite) (m : Memory) :
      ByteInterleaving source destination index 0 [writes] m (applyWrites writes m)
  | next {index left : Nat} {writes : List PeerWrite} {tail : List (List PeerWrite)} {m final : Memory}
      (rest : ByteInterleaving source destination (index + 1) left tail
        (let next := applyWrites writes m
         put next (destination + index) (next (source + index))) final) :
      ByteInterleaving source destination index (left + 1) (writes :: tail) m final

structure Layout (job : Job) (source state : Nat) : Prop where
  sourceAligned : source % 8 = 0
  stateAligned : state % 8 = 0
  sourceAddressable : source + job.sourceExtent < 2^64
  stateAddressable : state + job.stateExtent < 2^64
  disjoint : source + job.sourceExtent ≤ state ∨ state + job.stateExtent ≤ source ∨
    job.sourceExtent = 0

end Libp2p.Copy
