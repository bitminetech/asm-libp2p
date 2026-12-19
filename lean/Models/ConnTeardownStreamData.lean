import Requirements.ConnTeardown

namespace Libp2p.ConnTeardown

structure StreamData (a : Args) (r : StreamKill.Request) (load : Word → Word) : Prop where
  streams : load (a.state+1312) = word r.free.streams
  peers : load (a.state+1328) = word a.q.peers
  first : load (a.connection+1520) = StreamFree.index r.free
  live : load (a.connection+1528) = r.free.live
  cursor : load (a.connection+1544) = r.free.cursor
  current : load (a.connection+1464) = r.free.current
  header : load (a.stream r) = r.free.generation + 4294967296
  flags : load (a.stream r+24) = r.reset.flags
  kind : load (a.stream r+32) = r.kind
  peer : load (a.stream r+56) = r.free.peer
  tail : load (a.stream r+96) = r.free.tail
  bytes : load (a.stream r+104) = r.free.bytes
  next : load (a.stream r+112) = r.free.next
  proposals : load (a.stream r+288) = r.free.proposals.offset
  rpc : load (a.stream r+312) = r.free.rpc.offset
  outbound : word (StreamFree.gossip r.free) ≠ 0 → load (a.row r+80) = r.free.outbound
  inbound : word (StreamFree.gossip r.free) ≠ 0 → load (a.row r+88) = r.free.inbound
  rowFlags : word (StreamFree.gossip r.free) ≠ 0 → load (a.row r+72) = r.free.flags

structure StreamRest (a : Args) (r : StreamKill.Request) (load : Word → Word) : Prop where
  target : load (a.stream r+352) = r.target
  tag : load (a.stream r+48) = r.failure.tag
  extent : load a.actions = StreamKill.extent r
  start : load (a.actions+8) = StreamKill.offset r
  used : load (a.actions+16) = StreamKill.count r
  front : load (a.stream r+88) = StreamReset.head r.reset.nodes
  queue : StreamReset.Ready r.reset r.reset.nodes (fun i => load (a.state+word i))
  connections : load (a.state+1296) = word r.free.connections
  count : load (a.state+1320) = word r.free.count
  peers : load (a.state+1336) = word r.free.peerCount
  owner : load (a.stream r+8) = word r.free.owner
  prev : load (a.stream r+120) = r.free.prev
  right : word (StreamFree.right r.free) ≠ 0 →
    load (a.state+word (StreamFree.right r.free)) = StreamFree.index r.free

end Libp2p.ConnTeardown
