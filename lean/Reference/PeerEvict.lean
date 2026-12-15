import Reference.PeerRelease
import Reference.PeerAt

namespace Libp2p.PeerEvict

abbrev Word := BitVec 64

structure Entry where
  state : BitVec 32
  expires : Word
  deriving DecidableEq

structure Request where
  row : PeerRelease.Request
  count : Nat
  entry : Nat → Entry

def Valid (q : Request) : Prop :=
  PeerRelease.Valid q.row ∧ q.count ≤ PeerAt.maxPeers

def peer (peers : Word) (i : Nat) : Word := peers + BitVec.ofNat 64 (i * PeerAt.peerStride)
def topicRow (rows : Word) (q : Request) (i : Nat) : Word :=
  rows + BitVec.ofNat 64 (q.row.count * i * 8)

def Fields (get : Word → Word) (p : Word) (q : Request) : Prop :=
  get p = BitVec.ofNat 64 q.row.count ∧ get (p+8) = BitVec.ofNat 64 q.count

def Table (u32 : Word → BitVec 32) (u64 : Word → Word) (peers : Word) (q : Request) : Prop :=
  ∀ i < q.count, u32 (peer peers i + 4) = (q.entry i).state ∧
    u64 (peer peers i + 152) = (q.entry i).expires

def retained (q : Request) (i : Nat) : Prop := (q.entry i).state = 2#32
instance (q : Request) (i : Nat) : Decidable (retained q i) := inferInstanceAs (Decidable (_ = 2#32))

def expiry (q : Request) (slot : Option Nat) : Word :=
  match slot with
  | none => -1#64
  | some i => (q.entry i).expires

/-- Keep the leftmost retained slot with least unsigned expiry in this interval.
The largest u64 remains an eligible expiry. -/
def earliest (q : Request) (start : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    let rest := earliest q (start+1) n
    if retained q start ∧ (q.entry start).expires ≤ expiry q rest then some start else rest

def winner (q : Request) (start : Nat) := earliest q start (q.count - start)
def selected (q : Request) := winner q 0

def number (slot : Option Nat) : Word :=
  match slot with
  | none => 0
  | some i => BitVec.ofNat 64 (i+1)

def result (q : Request) := number (selected q)

def Best (q : Request) (start : Nat) : Option Nat → Prop
  | none => ∀ i, start ≤ i → i < q.count → ¬retained q i
  | some i => start ≤ i ∧ i < q.count ∧ retained q i ∧
    ∀ j, start ≤ j → j < q.count → retained q j →
      (q.entry i).expires ≤ (q.entry j).expires ∧
        ((q.entry i).expires = (q.entry j).expires → i ≤ j)

/-- Apply the existing release specification to exactly the selected slot. -/
def reference {M : Type} (setState : M → Word → BitVec 32 → M)
    (store : M → Word → Word → M) (rows peers : Word) (q : Request) (m : M) : M :=
  match selected q with
  | none => m
  | some i => PeerRelease.reference setState store (topicRow rows q i) (peer peers i) q.row m

end Libp2p.PeerEvict
