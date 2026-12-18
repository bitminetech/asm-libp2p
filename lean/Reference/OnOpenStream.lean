import Reference.Peer
import Reference.HeapAlloc
import Reference.Copy
import Reference.StreamOpen
import Reference.ActionReserve

namespace Libp2p.OnOpenStream

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := BitVec.ofNat 64

/-- The checked OPEN_STREAM event, its lookup table, and the snapshots of
the heap, stream and action list used on the selected path. -/
structure Request where
  handle : Word
  tag : Word
  count : Nat
  peers : Peer.Geometry
  headers : Nat → Word
  connectionHeader : Word
  heap : HeapAlloc.Request
  stream : StreamOpen.Request
  capacity : Nat
  offset : Nat
  used : Nat

def peer (q : Request) := word (Peer.lookup q.peers q.headers q.handle)
def conn (q : Request) := StreamOpen.conn q.stream
def phase (q : Request) := q.connectionHeader >>> 32
def bytes (q : Request) := q.count * 136
def copyJob (q : Request) : Copy.Job := ⟨0,bytes q,bytes q,0,0,bytes q⟩
def allocation (q : Request) := ((HeapAlloc.reference q.heap).head?.map Prod.snd).getD (0 : Word)
def action (q : Request) : ActionReserve.Request := ⟨q.capacity,q.offset,q.used,2,12⟩
def opened (q : Request) := StreamOpen.opened q.stream

inductive Outcome where
  | noPeer | noMemory | noStream | success
  deriving DecidableEq

def outcome (q : Request) :=
  if peer q = 0 then Outcome.noPeer
  else if phase q ≠ 6 then .noPeer
  else if allocation q = 0 then .noMemory
  else if opened q = 0 then .noStream
  else .success

def failure {M : Type} (store : M → Word → Word → M) (actions : Word)
    (q : Request) (reason : Word) (m : M) :=
  let a := action q
  let next := ActionReserve.appendRecord store actions a m
  if ShellEvent.Fits a then
    let dst := ShellEvent.dest actions a
    store (store next (dst+16) q.tag) (dst+24) reason
  else next

/-- A copied proposal block transfers to the stream-opening operation,
which releases it on failure. A full action list cannot publish a record. -/
def reference {M : Type} (allocate : M → HeapAlloc.Request → M)
    (copy : M → Copy.Job → M) (attempt : M → StreamOpen.Request → M)
    (report : M → Word → M) (q : Request) (m : M) :=
  if peer q = 0 then report m 6
  else if phase q ≠ 6 then report m 6
  else
    let m := allocate m q.heap
    if allocation q = 0 then report m 4
    else
      let m := attempt (copy m (copyJob q)) q.stream
      if opened q = 0 then report m 4 else m

end Libp2p.OnOpenStream
