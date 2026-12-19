import Reference.ScoreMeshLeave

namespace Libp2p.MeshRemove

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Profile := ScoreMeshLeave.Profile

structure Request where
  departure : ScoreMeshLeave.Request
  mesh : Word

def valid (q : Request) := ScoreMeshLeave.joined q.departure ∧ q.mesh ≠ 0

def remaining (q : Request) := q.departure.member &&& 0xfffffffffffffffd

def reference (p : Profile) (q : Request) : Word × Word × Word × Word :=
  let (status, failure) := ScoreMeshLeave.reference p q.departure
  (status, failure, remaining q, q.mesh - 1)

def update {M : Type} (p : Profile) (q : Request) (write : M → Word → Word → M)
    (cell topic : Word) (m : M) : M :=
  let scored := ScoreMeshLeave.applyUpdate p q.departure write cell m
  let r := reference p q
  write (write scored cell r.2.2.1) (topic+288) r.2.2.2

end Libp2p.MeshRemove
