import Reference.PeerOther

namespace Libp2p.PeerOther

/-- The loop's observations, in retirement order and before ISA address translation. -/
inductive Read where
  | phase (stateOffset : Nat)
  | peer (stateOffset : Nat)
  deriving DecidableEq

/-- Cursor and remaining count are updated once after each unsuccessful iteration. -/
def search (peer : BitVec 64) (excluded cursor : Nat) :
    List Entry → Nat × List Read
  | [] => (0, [])
  | entry :: entries =>
      if cursor = excluded then
        search peer excluded (cursor + stride) entries
      else if entry.phase ≠ 6#32 then
        let next := search peer excluded (cursor + stride) entries
        (next.1, .phase (cursor + 4) :: next.2)
      else if entry.peer ≠ peer then
        let next := search peer excluded (cursor + stride) entries
        (next.1, .phase (cursor + 4) :: .peer (cursor + 16) :: next.2)
      else
        (cursor, [.phase (cursor + 4), .peer (cursor + 16)])

end Libp2p.PeerOther
