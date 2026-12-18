import Reference.StreamNew
import Reference.StreamMsOut
import Reference.StreamPropose
import Reference.StreamFree

namespace Libp2p.StreamOpen

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := BitVec.ofNat 64

/-- A private outbound request together with the allocator snapshots used by
the selected operations. Each snapshot must describe the actual state at
the corresponding call. -/
structure Request where
  table : StreamNew.Request
  flags : Word
  nextId : Word
  target : Word
  tag : Word
  list : Word
  count : Word
  headerHeap : GSAlloc.Request
  offer : StreamPropose.Request
  cleanup : StreamFree.Request
  unused : HeapFree.Request

def quic (q : Request) := q.flags &&& 1024 ≠ 0
def yamux (q : Request) := q.flags &&& 2 ≠ 0
instance (q : Request) : Decidable (quic q) := by unfold quic; infer_instance
instance (q : Request) : Decidable (yamux q) := by unfold yamux; infer_instance
def wire (q : Request) : Word := if quic q then 0 else q.nextId
def following (q : Request) : Word := q.nextId + (if yamux q then 2 else 1)
def create (q : Request) := {q.table with wire := wire q, flags := 1}
def conn (q : Request) := StreamNew.conn (create q)
def slot (q : Request) := StreamNew.slot (create q)
def header : List Byte := "/multistream/1.0.0\n".toUTF8.data.toList.map UInt8.toBitVec
def hello (q : Request) : StreamMsOut.Request :=
  ⟨q.headerHeap, (slot q).toNat, none, 0, header⟩

inductive Outcome where
  | noSlot | noHeader | noProposal | opened
  deriving DecidableEq, Repr

def outcome (q : Request) :=
  if slot q = 0 then Outcome.noSlot
  else if StreamMsOut.status (hello q) ≠ 0 then .noHeader
  else if StreamPropose.status q.offer ≠ 0 then .noProposal
  else .opened

def opened (q : Request) := if outcome q = .opened then slot q else 0

def reserve {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  if quic q then m else store m (p+conn q+1488) (following q)

def configure {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let row := p + slot q
  let m := store m (row+24) 3
  let m := store m (row+352) q.target
  let m := store m (row+48) q.tag
  let m := store m (row+288) q.list
  store m (row+296) q.count

/-- Reserve the ID even if allocation fails. An unclaimed proposal block is
freed once. After slot allocation the new stream owns the proposals and all
queued chunks, so both late failure paths use the stream release operation. -/
def reference {M : Type} (store : M → Word → Word → M)
    (alloc send propose retire free : M → M) (p out : Word) (q : Request) (m : M) :=
  let m := alloc (reserve store p q m)
  if slot q = 0 then store (free m) out 0
  else
    let m := send (configure store p q m)
    if StreamMsOut.status (hello q) ≠ 0 then store (retire m) out 0
    else
      let m := propose m
      if StreamPropose.status q.offer ≠ 0 then store (retire m) out 0
      else store m out (slot q)

end Libp2p.StreamOpen
