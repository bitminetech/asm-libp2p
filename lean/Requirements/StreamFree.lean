import Reference.StreamFree
import Requirements.StreamReset

namespace Libp2p.StreamFree

structure Valid (q : Request) : Prop where
  reset : StreamReset.Valid q.reset
  rpc : HeapFree.Valid q.rpc
  proposals : HeapFree.Valid q.proposals
  heap : q.rpc.start = q.reset.heap.start ∧ q.proposals.start = q.reset.heap.start ∧
    q.rpc.top = q.reset.heap.top ∧ q.proposals.top = q.reset.heap.top
  disjoint : ((q.reset.nodes ++ [q.rpc,q.proposals]).map HeapFree.Request.offset |>.filter (· != 0)).Nodup
  lower : 2008 ≤ q.connections
  alignment : q.connections % 8 = 0 ∧ q.streams % 8 = 0 ∧ q.peers % 8 = 0
  owner : conn q + 1680 ≤ q.streams
  rows : q.streams + q.count * 368 ≤ q.peers
  records : q.peers + q.peerCount * 184 ≤ q.reset.heap.start
  slotValid : StreamIndex.RecordOffset q.streams q.count q.reset.slot
  count : q.count ≤ 2^32
  prev : q.prev = -1 ∨ (q.prev.toNat < q.count ∧ q.prev ≠ index q)
  next : q.next = -1 ∨ (q.next.toNat < q.count ∧ q.next ≠ index q)
  peer : q.peer = -1 ∨ q.peer.toNat < q.peerCount
  generation : q.generation.toNat < 2^32
  live : 1 ≤ q.live.toNat ∧ q.live.toNat ≤ 256

structure Inputs (read : Word → Word) (p a : Word) (q : Request) : Prop where
  queue : StreamReset.Inputs read p a q.reset
  tables : read (p+1296) = word q.connections ∧ read (p+1312) = word q.streams ∧
    read (p+1320) = word q.count ∧ read (p+1328) = word q.peers ∧ read (p+1336) = word q.peerCount
  header : read (p+slot q) = q.generation + 4294967296
  owner : read (p+slot q+8) = word q.owner
  kind : read (p+slot q+32) = q.kind
  peer : read (p+slot q+56) = q.peer
  tail : read (p+slot q+96) = q.tail
  bytes : read (p+slot q+104) = q.bytes
  next : read (p+slot q+112) = q.next
  prev : read (p+slot q+120) = q.prev
  proposals : read (p+slot q+288) = q.proposals.offset
  rpc : read (p+slot q+312) = q.rpc.offset
  leftLink : read (p+word (left q)) = index q
  rightLink : word (right q) ≠ 0 → read (p+word (right q)) = index q
  live : read (p+word (conn q)+1528) = q.live
  cursor : read (p+word (conn q)+1544) = q.cursor
  current : read (p+word (conn q)+1464) = q.current
  gossipRow : word (gossip q) ≠ 0 → read (p+word (gossip q)+80) = q.outbound ∧
    read (p+word (gossip q)+88) = q.inbound ∧ read (p+word (gossip q)+72) = q.flags
  stream : read a = slot q
  rpcArg : read (a+8) = q.rpc.offset
  proposalsArg : read (a+16) = q.proposals.offset
  number : read (a+24) = index q
  connection : read (a+32) = word (conn q)
  predecessor : read (a+40) = word (left q)
  successor : read (a+48) = word (right q)
  row : read (a+56) = word (gossip q)
  savedFlags : read (a+64) = q.reset.flags
  savedTail : read (a+72) = q.tail
  savedBytes : read (a+80) = q.bytes
  generation : read (a+88) = q.generation
  after : read (a+96) = q.next
  before : read (a+104) = q.prev
  count : read (a+112) = q.live
  drain : read (a+120) = q.cursor
  frame : read (a+128) = q.current
  outbound : word (gossip q) ≠ 0 → read (a+136) = q.outbound
  inbound : word (gossip q) ≠ 0 → read (a+144) = q.inbound
  ready : word (gossip q) ≠ 0 → read (a+152) = q.flags

end Libp2p.StreamFree
