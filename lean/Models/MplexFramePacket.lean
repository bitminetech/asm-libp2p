import Models.MplexFrameHistory

namespace Libp2p.MplexFrame
open Arm64

structure ReleaseWords (q : StreamFree.Request) (frame : Word) (m : Memory) : Prop where
  rpc : m.read64 (frame+72) = q.rpc.offset
  proposals : m.read64 (frame+80) = q.proposals.offset
  number : m.read64 (frame+88) = StreamFree.index q
  connection : m.read64 (frame+96) = word (StreamFree.conn q)
  prevLink : m.read64 (frame+104) = word (StreamFree.left q)
  nextLink : m.read64 (frame+112) = word (StreamFree.right q)
  row : m.read64 (frame+120) = word (StreamFree.gossip q)
  flags : m.read64 (frame+128) = q.reset.flags
  tail : m.read64 (frame+136) = q.tail
  bytes : m.read64 (frame+144) = q.bytes
  generation : m.read64 (frame+152) = q.generation
  next : m.read64 (frame+160) = q.next
  prev : m.read64 (frame+168) = q.prev
  count : m.read64 (frame+176) = q.live
  cursor : m.read64 (frame+184) = q.cursor
  current : m.read64 (frame+192) = q.current
  peer : word (StreamFree.gossip q) ≠ 0 →
    m.read64 (frame+200) = q.outbound ∧ m.read64 (frame+208) = q.inbound ∧ m.read64 (frame+216) = q.flags

structure EndPacket (q : MuxEndFrame.Request) (frame : Word) (m : Memory) : Prop where
  slot : m.read64 (frame+64) = StreamKill.slot q.kill
  handle : m.read64 (frame+224) = q.kill.handle
  reason : m.read64 (frame+232) = 7
  connection : m.read64 (frame+240) = word q.connection
  live : m.read64 (frame+248) = q.live
  release : MuxEndFrame.matched q → q.kill.failure.reason = 7 ∧ ReleaseWords q.kill.free frame m

end Libp2p.MplexFrame
