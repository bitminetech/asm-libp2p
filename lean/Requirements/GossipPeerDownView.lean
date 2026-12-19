import Requirements.GossipPeerDown

namespace Libp2p.GossipPeerDown

abbrev View := Word → Word

def writeView (m : View) (x v : Word) : View := fun y => if y = x then v else m y

/-- Promise fields form a separate array. The other record words are untouched. -/
def drop (a : Args) (m : View) : View := fun y =>
  if (List.range PromiseDropPeer.capacity).any (fun i => PromiseDropPeer.record a.table i == y)
  then PromiseDropPeer.afterDeparture a.q.peer (m y) else m y

def finalView (p : Profile) (a : Args) (m : View) : View :=
  (reference p writeView a.state a.q (drop a m)).2.2

def agrees (a : Args) (read m : View) := ∀ x, a.dataWord x → read x = m x

def publicFields (a : Args) (read : View) : Prop :=
  Inputs a read ∧ Geometry a

end Libp2p.GossipPeerDown
