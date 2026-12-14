import Reference.PeerFind

namespace Libp2p.PeerFind

/-- The abstract loop records which slots are visited and which invoke the linked comparator. -/
structure Visit where
  offset : Nat
  compare : Bool

def search (id : PeerID) (cursor : Nat) : List Entry → Nat × List Visit
  | [] => (0, [])
  | entry :: rest =>
    let compare := entry.occupancy != 0#32
    let visit := { offset := cursor, compare }
    if qualifies id entry then (cursor, [visit])
    else
      let result := search id (cursor + stride) rest
      (result.1, visit :: result.2)

end Libp2p.PeerFind
