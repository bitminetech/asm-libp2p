import Reference.FanoutList
import Requirements.Candidates

namespace Libp2p.FanoutList

structure Args where
  peers : Word
  column : Word
  transfer : Word
  list : Word
  topic : Word
  drbg : Word
  q : Request

def covers (p : Word) (n : Nat) (x : Word) := ∃ i, i < n ∧ x = p + word i

def disjoint (p : Word) (m : Nat) (r : Word) (n : Nat) :=
  ∀ x, covers p m x → ¬covers r n x

def Args.item (a : Args) (i : Nat) := Candidates.cell a.list i

def Args.flags (a : Args) (i : Nat) := Candidates.entry a.column (initial a.q) i

def Args.buffers (a : Args) : List (Word × Nat) :=
  [(a.peers,184*a.q.count), (a.column,Candidates.columnBytes (initial a.q)),
   (a.transfer,48), (a.list,262144), (a.topic,456), (a.drbg,40)]

def Args.data (a : Args) (x : Word) :=
  ∃ p n, (p,n) ∈ a.buffers ∧ covers p n x

def Args.control (a : Args) (x : Word) :=
  x = a.transfer ∨ x = a.transfer+8 ∨ x = a.transfer+16 ∨
  x = a.transfer+24 ∨ x = a.transfer+32 ∨ x = a.transfer+40

def Args.edit (a : Args) (x : Word) :=
  x = a.topic+304 ∨ x = a.topic+296 ∨ x = a.transfer ∨
  x = a.transfer+16 ∨ x = a.transfer+32 ∨ ∃ i, i < a.q.count ∧ x = a.flags i

def Args.writes (a : Args) (x : Word) :=
  (∃ p, a.edit p ∧ covers p 8 x) ∨
  covers a.list (4*a.q.count) x ∨ covers (a.drbg+32) 8 x

structure Geometry (a : Args) : Prop where
  valid : Candidates.Valid (initial a.q)
  degree : a.q.degree < 2^64
  spans : ∀ p n, (p,n) ∈ a.buffers → p.toNat + n ≤ 2^64
  aligned : ∀ p n, (p,n) ∈ a.buffers → p.toNat % 8 = 0
  separate : a.buffers.Pairwise fun p r => disjoint p.1 p.2 r.1 r.2

def Transfer (a : Args) (load : Word → Word) :=
  load a.transfer = word a.q.count ∧ load (a.transfer+8) = word a.q.stride ∧
  load (a.transfer+16) = word a.q.degree ∧ load (a.transfer+24) = 0 ∧
  load (a.transfer+32) = a.q.floor ∧ load (a.transfer+40) = a.q.now

def Seed (a : Args) (load : Word → Word) (byteAt : Word → BitVec 8) :=
  load (a.drbg+32) = a.q.counter ∧
  ∀ i : Fin 32, byteAt (a.drbg + word i.val) = a.q.key[i.val].toBitVec

structure Inputs (a : Args) (load : Word → Word) (read : Word → Index)
    (byteAt : Word → BitVec 8) : Prop where
  peers : Candidates.Inputs load read a.peers a.column (initial a.q)
  header : Transfer a load
  previous : load (a.topic+296) = a.q.previous
  seed : Seed a load byteAt

def rowsAt (q : Request) (i : Nat) :=
  ((List.range i).map (permuted q)).foldl mark q.rows

def scanAt (q : Request) (i : Nat) := {initial q with rows := rowsAt q i}

def Marked (a : Args) (i : Nat) (load : Word → Word) (read : Word → Index) :=
  Candidates.Inputs load read a.peers a.column (scanAt a.q i) ∧
  (∀ j, j < limit a.q → read (a.item j) = permuted a.q j) ∧
  load (a.topic+296) = word (limit a.q) ∧ load (a.topic+304) = a.q.now ∧
  load (a.drbg+32) = counterAfter a.q ∧
  load (a.transfer+8) = word a.q.stride ∧ load (a.transfer+24) = 0 ∧
  load (a.transfer+40) = a.q.now

def Output (a : Args) (load : Word → Word) (read : Word → Index) :=
  let (_,now,size,counter,_,peers) := reference a.q
  Candidates.Inputs load read a.peers a.column (finalScan a.q) ∧
  load (a.topic+296) = size ∧ load (a.topic+304) = now ∧
  load (a.drbg+32) = counter ∧ load a.transfer = word peers.length ∧
  load (a.transfer+8) = word a.q.stride ∧ load (a.transfer+16) = 4 ∧
  load (a.transfer+24) = 0 ∧ load (a.transfer+32) = 0xfff0000000000000 ∧
  load (a.transfer+40) = now ∧ Candidates.Contents read a.list peers

/-- The key and counter may differ. As in Shuffle, the permutation of the
    active positions is disclosed when a new fanout is drawn. -/
def SamePublic (a b : Args) :=
  a.peers = b.peers ∧ a.column = b.column ∧ a.transfer = b.transfer ∧
  a.list = b.list ∧ a.topic = b.topic ∧ a.drbg = b.drbg ∧
  initial a.q = initial b.q ∧ a.q.previous = b.q.previous ∧ a.q.degree = b.q.degree ∧
  (a.q.previous = 0 → ∀ i, i < (pool a.q).length →
    Shuffle.order a.q.key a.q.counter (pool a.q).length i =
      Shuffle.order b.q.key b.q.counter (pool b.q).length i)

end Libp2p.FanoutList
