import Models.MplexFramePacket

namespace Libp2p.MplexFrame
open Arm64

structure SourceWord (a : Args) (m : Memory) (p v : Word) : Prop where
  fits : ∀ x, covers p 8 x → covers a.state a.extent x
  value : m.read64 p = v

structure PeerData (a : Args) (m : Memory) : Prop where
  peers : SourceWord a m (a.state+1328) (word a.q.finish.kill.free.peers)
  outbound : SourceWord a m (a.gossip+80) a.q.finish.kill.free.outbound
  inbound : SourceWord a m (a.gossip+88) a.q.finish.kill.free.inbound
  flags : SourceWord a m (a.gossip+72) a.q.finish.kill.free.flags

structure ReleaseData (a : Args) (m : Memory) : Prop where
  rpc : SourceWord a m (a.row+312) a.q.finish.kill.free.rpc.offset
  proposals : SourceWord a m (a.row+288) a.q.finish.kill.free.proposals.offset
  live : SourceWord a m (a.connection+1528) a.q.finish.kill.free.live
  cursor : SourceWord a m (a.connection+1544) a.q.finish.kill.free.cursor
  flags : SourceWord a m (a.row+24) a.q.finish.kill.reset.flags
  tail : SourceWord a m (a.row+96) a.q.finish.kill.free.tail
  bytes : SourceWord a m (a.row+104) a.q.finish.kill.free.bytes
  prev : SourceWord a m (a.row+120) a.q.finish.kill.free.prev
  streams : SourceWord a m (a.state+1312) (word a.q.finish.kill.free.streams)
  next : SourceWord a m (a.row+112) a.q.finish.kill.free.next
  kind : SourceWord a m (a.row+32) a.q.finish.kill.free.kind
  peer : a.q.finish.kill.free.kind = 1 ∨ a.q.finish.kill.free.kind = 2 →
    SourceWord a m (a.row+56) a.q.finish.kill.free.peer
  gossip : a.q.finish.kill.free.kind = 1 ∨ a.q.finish.kill.free.kind = 2 →
    a.q.finish.kill.free.peer ≠ -1 → PeerData a m

structure FrameData (a : Args) (m : Memory) : Prop where
  header : SourceWord a m a.row (a.q.finish.kill.free.generation + 4294967296)
  width : a.q.finish.kill.free.generation.toNat < 2^32
  flags : SourceWord a m (a.connection+1480) (signal a.q)
  release : MuxEndFrame.matched a.q.finish → ReleaseData a m

end Libp2p.MplexFrame
