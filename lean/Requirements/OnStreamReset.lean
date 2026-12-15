import Reference.OnStreamReset
import Requirements.StreamReset

namespace Libp2p.OnStreamReset

structure Valid (q : Request) : Prop where
  table : OnStreamClose.Valid q.row
  extent : q.row.extent = q.reset.heap.extent
  queue : found q → StreamReset.Valid q.reset
  slot : found q → q.reset.slot = OnStreamClose.slot q.row
  flags : found q → q.reset.flags = OnStreamClose.flags q.row

def Inputs (load : Word → Word) (p ev : Word) (q : Request) :=
  OnStreamClose.DataAt load p ev q.row ∧
  (found q → load (StreamReset.record p q.reset+88) = StreamReset.head q.reset.nodes ∧
    StreamReset.Ready q.reset q.reset.nodes (fun i => load (p+word i)))

def Outcome (q : Request) :=
  selected q = (if found q then q.reset.slot else 0) ∧
    (found q → StreamReset.Outcome q.reset)

end Libp2p.OnStreamReset
