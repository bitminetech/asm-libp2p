import Reference.GossipPeerUp
import Requirements.StreamOpen

namespace Libp2p.GossipPeerUp

def Request.extent (q : Request) := q.stream.extent

structure Valid (q : Request) : Prop where
  size : q.peers % 8 = 0 ∧ 2008 ≤ q.peers ∧ q.peers + q.capacity * 184 ≤ q.extent
  peer : q.index < q.capacity
  rings : DwRing.Layout q.extent q.rings q.capacity q.width
  owner : q.stream.table.peer = word q.index
  stream : StreamOpen.Valid q.stream
  gossip : q.stream.target = 2 ∧ q.stream.tag = 0 ∧ q.stream.list = 0 ∧
    q.stream.count = count q ∧ GsProposal.Valid q.stream.offer.v12 q.stream.offer.v13

structure Inputs (read : Word → Word) (p a : Word) (q : Request) : Prop where
  index : read a = word q.index
  peers : read (p+1328) = word q.peers
  slots : read (p+1176) = word q.width
  ringBase : read (p+1480) = word q.rings
  primary : read (p+peer q+8) = word q.stream.table.owner
  table : read (p+1296) = word q.stream.table.connections
  v12 : read (p+1160) = q.stream.offer.v12
  v13 : read (p+1208) = q.stream.offer.v13

def Correct (q : Request) :=
  Zero.Fits (job q) ∧
  DwRing.ringOffset q.rings q.width q.index + bytes q ≤ q.extent ∧
  StreamOpen.Correct q.stream ∧
  (opened q ≠ 0 → indexOf q = StreamNew.index (StreamOpen.create q.stream))

end Libp2p.GossipPeerUp
