import Reference.ShellConnEvent

namespace Libp2p.ShellDrop
open ShellConnEvent
abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

/-- The socket is the sole outstanding native ownership token. -/
structure Lease where
  socket : U64
  exclusive : Bool
  quiescent : Bool
  nonlingering : Bool

def Eligible (l : Lease) : Prop :=
  l.socket ≠ -1 ∧ l.exclusive = true ∧ l.quiescent = true ∧ l.nonlingering = true

def released (l : Lease) (q : Request) : List U64 :=
  if Fits q then [l.socket] else []

def remaining (l : Lease) (q : Request) : Option Lease :=
  if Fits q then none else some l

/-- Append CLOSED, then invalidate only the socket, state and pending length. -/
def commit {M : Type} (put : M → U64 → U64 → M) (entry events : U64) (q : Request) (m : M) :=
  if Fits q then
    let recorded := appendRecord put events q m
    put (put (put recorded entry (-1)) (entry + 16) 0) (entry + 24) 0
  else m

end Libp2p.ShellDrop
