import Reference.RandomBelow

namespace Libp2p.Shuffle

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Peer := BitVec 32
abbrev Key := Vector UInt8 32

def seed (key : Key) (counter : Word) : RandomBlock.Seed :=
  Vector.ofFn fun i => if h : i.val < 32 then key[i.val]
    else UInt8.ofBitVec (counter.extractLsb' ((i.val-32)*8) 8)

def pick (key : Key) (counter : Word) (bound : Nat) :=
  (RandomBelow.reference (seed key counter) (word bound)).toNat

/-- One exchange in the active range, using relative indices. -/
def exchange (i j k : Nat) := if k = i then j else if k = j then i else k

/-- Each step fixes the last remaining position before shuffling the shorter prefix.
    Entries at and above the initial count retain their original positions. -/
def order (key : Key) (counter : Word) : Nat → Nat → Nat
  | 0 => id
  | 1 => id
  | n+2 => exchange (pick key counter (n+2)) (n+1) ∘ order key (counter+1) (n+1)

def reference (key : Key) (counter : Word) (n : Nat) (peers : Nat → Peer) :=
  peers ∘ order key counter n

def next (counter : Word) (n : Nat) := counter + word (n-1)

/-- The disclosed shuffle choices in chronological order. -/
def choices (key : Key) (counter : Word) : Nat → List Nat
  | 0 => []
  | 1 => []
  | n+2 => pick key counter (n+2) :: choices key (counter+1) (n+1)

end Libp2p.Shuffle
