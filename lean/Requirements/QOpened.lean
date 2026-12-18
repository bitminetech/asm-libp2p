import Reference.QOpened
import Requirements.StreamNew
import Requirements.StreamAbort

namespace Libp2p.QOpened

def Request.capacity (q : Request) := q.abort.failure.extent
def binds (q : Request) := decision q = .bind ∨ (decision q = .create ∧ allocated q ≠ 0)
def rejects (q : Request) := decision q = .reject ∨ (decision q = .create ∧ allocated q = 0)
def chosen (q : Request) := if q.tag = 0 then allocated q else localSlot q

structure Valid (q : Request) : Prop where
  streams : Stream.Valid q.extent q.streams
  lookup : q.lookup.handle = q.connection
  owner : localSlot q ≠ 0 → q.owner < q.lookup.geometry.count
  phaseWord : inbound q ≠ 0 → phase q = (q.lookup.phase q.lookup.index).setWidth 64
  create : decision q = .create → StreamNew.Valid q.create
  inboundRequest : decision q = .create → q.create.extent = q.extent ∧
    StreamNew.conn q.create = inbound q ∧ q.create.wire = q.wire ∧ q.create.flags = 0 ∧
    q.create.streams.offset = q.streams.start ∧ q.create.streams.heads.length = q.streams.count
  binding : binds q → q.binding.extent = q.extent ∧ q.binding.handle = q.wire ∧
    word q.binding.slot = chosen q ∧ q.binding.geometry.start = q.streams.start ∧
    q.binding.geometry.count = q.streams.count
  abort : decision q = .abort → StreamAbort.Valid q.abort
  pending : decision q = .abort → q.abort.reset.heap.extent = q.extent ∧
    StreamAbort.slot q.abort = localSlot q ∧ q.abort.handle = q.tag ∧ q.abort.failure.reason = 4
  capacity : ShellEvent.Valid ⟨q.capacity,q.abort.failure.offset,q.abort.failure.count,2,12⟩
  events : q.events % 8 = 0 ∧ 2008 ≤ q.events ∧ q.events + q.header.size.toNat ≤ q.extent
  queue : QRoom.EventListCapacity q.header

structure Inputs (read : Word → Word) (p a l : Word) (q : Request) : Prop where
  size : read a = 40
  kind : read (a+8) = 6
  wire : read (a+16) = q.wire
  connection : read (a+24) = q.connection
  tag : read (a+32) = q.tag
  table : read (p+1312) = word q.streams.start
  length : read (p+1320) = word q.streams.count
  headers : ∀ i, i < q.streams.count →
    read (p+word (q.streams.start+i*368)) = q.headers (q.streams.start+i*368)
  existing : localSlot q ≠ 0 → read (p+localSlot q+16) = q.existing
  owner : localSlot q ≠ 0 → read (p+localSlot q+8) = word q.owner
  connections : read (p+1296) = word q.lookup.geometry.start
  flags : localSlot q ≠ 0 → read (p+ownerOffset q+8) = q.flags
  transport : localSlot q ≠ 0 → read (p+ownerOffset q+1664) = q.transport
  phase : inbound q ≠ 0 → read (p+inbound q) = q.connectionHeader
  events : read (p+1504) = word q.events
  actionSize : read l = word q.capacity
  actionBase : read (l+8) = word q.abort.failure.offset
  actionUsed : read (l+16) = word q.abort.failure.count

def Correct (q : Request) :=
  (decision q = .create → StreamNew.Outcome q.create) ∧
  (decision q = .abort → StreamAbort.Outcome q.abort) ∧
  (binds q → q.wire ≠ 0 ∧ word q.binding.slot = chosen q ∧ q.binding.handle = q.wire) ∧
  (rejects q → q.wire ≠ 0 ∧ ((QReset.reference (reset q)).isSome = true ↔ (reset q).fits))

end Libp2p.QOpened
