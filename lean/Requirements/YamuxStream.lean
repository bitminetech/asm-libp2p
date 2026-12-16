import Reference.YamuxStream
import Requirements.StreamNew

namespace Libp2p.YamuxStream

structure Valid (q : Request) : Prop where
  stream : StreamNew.Valid q.stream
  remote : q.stream.flags = 0
  first : q.side = 0 ∨ q.side = 1
  idRange : 0 < q.stream.wire.toNat ∧ q.stream.wire.toNat < 2^32
  lookup : MuxFind.Valid (query q q.side)
  head : q.stream.head = MuxFind.headIndex q.chain
  length : q.stream.count.toNat = q.chain.length
  live : ∀ e ∈ q.chain, ∃ w, q.stream.streams.heads[e.index]? = some w ∧ AllocSlot.vacant w = false
  queue : q.resets.toNat ≤ 6
  backlog : q.backlog.toNat ≤ 256

structure Inputs (load : Word → Word) (p arg : Word) (q : Request) : Prop where
  connection : load arg = conn q
  id : load (arg+8) = q.stream.wire
  side : load (arg+16) = q.side
  flags : load (p+conn q+8) = q.flags
  backlog : load (p+conn q+1536) = q.backlog
  count : load (p+conn q+1632) = q.resets
  base : load (p+1296) = word q.stream.connections
  start : load (p+1312) = word q.stream.streams.offset
  capacity : load (p+1320) = word q.stream.streams.heads.length
  peer : load (p+conn q+16) = q.stream.peer
  head : load (p+conn q+1520) = q.stream.head
  live : load (p+conn q+1528) = q.stream.count
  rows : AllocSlot.Table load p q.stream.streams (word q.stream.streams.offset) q.stream.streams.heads
  chain : MuxFind.ChainAt load p (query q q.side) q.chain

end Libp2p.YamuxStream
