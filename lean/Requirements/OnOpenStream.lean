import Reference.OnOpenStream
import Requirements.HeapAlloc
import Requirements.StreamOpen

namespace Libp2p.OnOpenStream

def Request.extent (q : Request) := q.heap.extent
def online (q : Request) := peer q ≠ 0 ∧ phase q = 6
def selected (q : Request) := online q ∧ allocation q ≠ 0
def failed (q : Request) := outcome q ≠ .success
def reason (q : Request) : Word := if outcome q = .noPeer then 6 else 4

/-- The dispatcher already checked the event header, list bounds and framing.
The stream snapshot describes the state after allocating and copying the list. -/
structure Valid (q : Request) : Prop where
  peers : Peer.Valid q.extent q.peers
  count : 1 ≤ q.count ∧ q.count ≤ 4
  connections : peer q ≠ 0 → q.stream.table.connections % 8 = 0 ∧
    2008 ≤ q.stream.table.connections ∧
    q.stream.table.connections + (q.stream.table.owner+1)*1680 ≤ q.extent
  heap : online q → HeapAlloc.Valid q.heap
  request : q.heap.bytes = bytes q
  stream : selected q → StreamOpen.Valid q.stream
  app : selected q → q.stream.extent = q.extent ∧ q.stream.target = 3 ∧
    q.stream.tag = q.tag ∧ q.stream.list = allocation q ∧ q.stream.count = word q.count
  actions : ShellEvent.Valid (action q)

structure Inputs (read : Word → Word) (p a l : Word) (q : Request) : Prop where
  handle : read (a+16) = q.handle
  tag : read (a+24) = q.tag
  count : read (a+32) = word q.count
  table : read (p+1328) = word q.peers.start
  length : read (p+1336) = word q.peers.count
  headers : ∀ i, i < q.peers.count →
    read (p+word (q.peers.start+i*184)) = q.headers (q.peers.start+i*184)
  owner : peer q ≠ 0 → read (p+peer q+8) = word q.stream.table.owner
  connections : peer q ≠ 0 → read (p+1296) = word q.stream.table.connections
  phase : peer q ≠ 0 → read (p+conn q) = q.connectionHeader
  actionSize : read l = word q.capacity
  actionBase : read (l+8) = word q.offset
  actionUsed : read (l+16) = word q.used

def Checked (read : Word → Word) (byte : Word → Byte) (arg : Word) (q : Request) :=
  ∀ i < q.count, let a := arg+word (40+i*136)
    let n := (read a).toNat
    1 ≤ n ∧ n ≤ 128 ∧ (∀ j < n, byte (a+word (8+j)) ≠ 10) ∧
    (i = 0 → selected q → StreamOpen.ready q.stream →
      q.stream.offer.bytes = (List.range n).map (fun j => byte (a+word (8+j))))

def Correct (q : Request) :=
  (online q → HeapAlloc.Outcome q.heap) ∧
  (selected q → StreamOpen.Correct q.stream ∧
    allocation q ≠ 0 ∧ (allocation q).toNat + bytes q ≤ q.extent) ∧
  (failed q → ShellEvent.Fits (action q) →
    q.offset + q.used + 32 ≤ q.capacity ∧ (q.used+32)%8 = 0)

end Libp2p.OnOpenStream
