import Reference.StreamReset
import Reference.StreamIndex

namespace Libp2p.StreamFree

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  reset : StreamReset.Request
  rpc : HeapFree.Request
  proposals : HeapFree.Request
  connections : Nat
  owner : Nat
  streams : Nat
  count : Nat
  peers : Nat
  peerCount : Nat
  kind : Word
  peer : Word
  prev : Word
  next : Word
  tail : Word
  bytes : Word
  generation : Word
  live : Word
  cursor : Word
  current : Word
  outbound : Word
  inbound : Word
  flags : Word

def Request.extent (q : Request) := q.reset.heap.extent
def slot (q : Request) := word q.reset.slot
def index (q : Request) := word (StreamIndex.slotIndex q.streams q.reset.slot)
def conn (q : Request) := q.connections + q.owner * 1680
def left (q : Request) :=
  if q.prev = -1 then conn q + 1520 else q.streams + q.prev.toNat * 368 + 112
def right (q : Request) :=
  if q.next = -1 then 0 else q.streams + q.next.toNat * 368 + 120
def gossip (q : Request) :=
  if (q.kind = 1 ∨ q.kind = 2) ∧ q.peer ≠ -1 then q.peers + q.peer.toNat * 184 else 0

def disconnect (q : Request) (v : Word) := if v = index q then -1 else v
def readiness (q : Request) :=
  if q.outbound = index q then q.flags &&& (~~~14) else q.flags

/-- Restore fields that reset clears, keeping the generation with the used bit off. -/
def retire {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let a := p + slot q
  let m := write (write m (a+24) q.reset.flags) (a+96) q.tail
  let m := write (write m (a+104) q.bytes) a q.generation
  write m (p+word (left q)) q.next

def unlink {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  if word (right q) = 0 then m else write m (p+word (right q)) q.prev

def detach {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let c := p+word (conn q)
  let m := write m (c+1528) (q.live-1)
  let m := write m (c+1544) (disconnect q q.cursor)
  write m (c+1464) (disconnect q q.current)

def leave {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let a := p+word (gossip q)
  let m := write m (a+80) (disconnect q q.outbound)
  let m := write m (a+72) (readiness q)
  write m (a+88) (disconnect q q.inbound)

/-- The queue, RPC allocation and proposal allocation are released in that order.
Only the calling convention's private stack updates are supplied by the ISA. -/
def release {M : Type} (write : M → Word → Word → M) (marshal : M → Word → M)
    (rpcArg proposalArg : M → M) (p : Word) (q : Request) (m : M) :=
  let m := StreamReset.reference write marshal p q.reset q.reset.nodes m
  let m := HeapFree.expected write p q.rpc (rpcArg m)
  HeapFree.expected write p q.proposals (proposalArg m)

def reference {M : Type} (write : M → Word → Word → M) (marshal : M → Word → M)
    (rpcArg proposalArg : M → M) (p : Word) (q : Request) (m : M) :=
  let m := release write marshal rpcArg proposalArg p q m
  let m := detach write p q (unlink write p q (retire write p q m))
  if word (gossip q) = 0 then m else leave write p q m

end Libp2p.StreamFree
