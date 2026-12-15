namespace Libp2p.PeerRelease

abbrev Word := BitVec 64

/-- The configured number of 64-byte PeerTopic entries per peer. -/
structure Request where
  topics : Nat

def Request.count (q : Request) := q.topics * 8
def Request.span (q : Request) := q.count * 8

def Valid (q : Request) : Prop := 1 ≤ q.topics ∧ q.topics ≤ 4096
def SameLayout (q r : Request) : Prop := q.topics = r.topics
def displacement (i : Nat) := BitVec.ofNat 64 i
def cell (row : Word) (i : Nat) := row + displacement (i * 8)

/-- The entire row is reset, including the unused words in each entry. -/
def clear {M : Type} (store : M → Word → Word → M) (row : Word) (i : Nat) (m : M) : Nat → M
  | 0 => m
  | n+1 => clear store row (i+1) (store m (cell row i) 0) n

/-- Release sets the state field to PS_FREE and preserves the generation at offset zero. -/
def reference {M : Type} (setState : M → Word → BitVec 32 → M)
    (store : M → Word → Word → M) (row peer : Word) (q : Request) (m : M) : M :=
  clear store row 0 (setState m (peer + 4) 0) q.count

end Libp2p.PeerRelease
