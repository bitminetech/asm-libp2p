import Reference.StreamPropose
import Requirements.StreamMsProto
import Requirements.StreamMsOut

namespace Libp2p.StreamPropose

structure Valid (q : Request) : Prop where
  index : q.index < 2^64
  list : q.proposals < 2^64
  extent : q.stream + 312 ≤ q.heap.extent
  config : 1216 ≤ q.heap.extent
  gossip : q.proposals = 0 → GsProposal.Valid q.v12 q.v13 ∧ StreamMsOut.Valid q.gossip
  app : q.proposals ≠ 0 → StreamMsProto.Valid q.app ∧ q.entry < 2^64

def Inputs (load : Word → Word) (p a : Word) (q : Request) :=
  load a = word q.stream ∧ load (p+word q.stream+288) = word q.proposals ∧
  load (p+word q.stream+304) = word q.index ∧
  (q.proposals = 0 → load (p+520+640) = q.v12 ∧ load (p+520+688) = q.v13)

def Correct (q : Request) :=
  if q.proposals = 0 then StreamMsOut.Correct q.gossip else StreamMsProto.Correct q.app

end Libp2p.StreamPropose
