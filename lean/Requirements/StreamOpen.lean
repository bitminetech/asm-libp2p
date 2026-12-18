import Reference.StreamOpen
import Requirements.StreamNew
import Requirements.StreamPropose
import Requirements.StreamFree

namespace Libp2p.StreamOpen

def Request.extent (q : Request) := q.table.extent

def ready (q : Request) := slot q ≠ 0 ∧ StreamMsOut.status (hello q) = 0
def release (q : Request) := slot q ≠ 0 ∧
  (StreamMsOut.status (hello q) ≠ 0 ∨ StreamPropose.status q.offer ≠ 0)

structure Valid (q : Request) : Prop where
  table : StreamNew.Valid (create q)
  target : (q.target = 2 ∧ q.list = 0 ∧ q.tag = 0 ∧
      GsProposal.Valid q.offer.v12 q.offer.v13 ∧ q.count = 1 + q.offer.v12 + q.offer.v13) ∨
    (q.target = 3 ∧ q.list ≠ 0 ∧ q.count ≠ 0 ∧ q.list.toNat + 136*q.count.toNat ≤ q.extent)
  empty : slot q = 0 → HeapFree.Valid q.unused ∧ q.unused.offset = q.list ∧
    q.unused.extent = q.extent
  header : slot q ≠ 0 → StreamMsOut.Valid (hello q) ∧ q.headerHeap.extent = q.extent
  proposal : ready q → StreamPropose.Valid q.offer ∧ q.offer.stream = (slot q).toNat ∧
    q.offer.index = 0 ∧ q.offer.proposals = q.list.toNat ∧
    q.offer.tail = some (hello q).queue.offset.toNat ∧ q.offer.pending = 20 ∧
    q.offer.heap.extent = q.extent
  retire : release q → StreamFree.Valid q.cleanup ∧ q.cleanup.extent = q.extent ∧
    StreamFree.slot q.cleanup = slot q ∧ q.cleanup.kind = 0 ∧ q.cleanup.prev = -1 ∧
    q.cleanup.next = q.table.head ∧ q.cleanup.owner = q.table.owner ∧
    q.cleanup.connections = q.table.connections ∧ q.cleanup.streams = q.table.streams.offset ∧
    q.cleanup.rpc.offset = 0 ∧ q.cleanup.proposals.offset = q.list ∧
    q.cleanup.reset.flags = 3 ∧ q.cleanup.live = q.table.count + 1

structure Inputs (read : Word → Word) (p a : Word) (q : Request) : Prop where
  connection : read a = conn q
  target : read (a+8) = q.target
  tag : read (a+16) = q.tag
  proposals : read (a+24) = q.list
  count : read (a+32) = q.count
  flags : read (p+conn q+8) = q.flags
  id : ¬quic q → read (p+conn q+1488) = q.nextId

def Correct (q : Request) :=
  StreamNew.Outcome (create q) ∧
  (opened q ≠ 0 ↔ ready q ∧ StreamPropose.status q.offer = 0) ∧
  (opened q = 0 ↔ slot q = 0 ∨ release q) ∧
  (opened q ≠ 0 → opened q = slot q ∧ StreamMsOut.Correct (hello q) ∧
    StreamPropose.Correct q.offer) ∧
  (slot q = 0 → HeapFree.Outcome q.unused)

end Libp2p.StreamOpen
