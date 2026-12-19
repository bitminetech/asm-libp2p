import Reference.FanoutMaintain
import Requirements.Candidates

namespace Libp2p.FanoutMaintain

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
   (a.transfer,64), (a.list,262144), (a.topic,456), (a.drbg,40)]

def Args.data (a : Args) (x : Word) :=
  ∃ p n, (p,n) ∈ a.buffers ∧ covers p n x

def Args.control (a : Args) (x : Word) :=
  x = a.transfer ∨ x = a.transfer+8 ∨ x = a.transfer+16 ∨
  x = a.transfer+24 ∨ x = a.transfer+32 ∨ x = a.transfer+40 ∨ x = a.transfer+48 ∨ x = a.transfer+56

def Args.edit (a : Args) (x : Word) :=
  x = a.topic ∨ x = a.topic+296 ∨ x = a.transfer ∨
  x = a.transfer+16 ∨ x = a.transfer+24 ∨ ∃ i, i < a.q.count ∧ x = a.flags i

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
  Candidates.Transfer load a.transfer (intake a.q) ∧
  load (a.transfer+48) = word a.q.degree ∧ load (a.transfer+56) = a.q.ttl

def Topic (a : Args) (load : Word → Word) (used : Word) :=
  load a.topic = used ∧ load (a.topic+8) = a.q.flags ∧
  load (a.topic+288) = a.q.mesh ∧ load (a.topic+304) = a.q.last ∧
  load (a.topic+312) = a.q.peers

def Seed (a : Args) (load : Word → Word) (byteAt : Word → BitVec 8) :=
  load (a.drbg+32) = a.q.counter ∧
  ∀ i : Fin 32, byteAt (a.drbg + word i.val) = a.q.key[i.val].toBitVec

structure Inputs (a : Args) (load : Word → Word) (read : Word → Index)
    (byteAt : Word → BitVec 8) : Prop where
  peers : Candidates.Inputs load read a.peers a.column (intake a.q)
  header : Transfer a load
  topic : Topic a load a.q.used
  seed : Seed a load byteAt

def clearedAt (q : Request) (i : Nat) (j : Nat) :=
  if j < i then cleared q j else q.rows j

def keptAt (q : Request) (i : Nat) := ((retained q).take i).foldl mark (cleared q)

def rowsAt (q : Request) (i : Nat) :=
  ((List.range i).map (permuted q)).foldl mark (survivors q)

def scanAt (q : Request) (i : Nat) := {initial q with rows := rowsAt q i}

def Marked (a : Args) (i : Nat) (load : Word → Word) (read : Word → Index) :=
  Candidates.Inputs load read a.peers a.column (scanAt a.q i) ∧
  (∀ j, j < limit a.q → read (a.item j) = permuted a.q j) ∧
  load (a.topic+296) = sizeAfter a.q ∧ load a.topic = usedAfter a.q ∧
  load (a.drbg+32) = counterAfter a.q

def Output (a : Args) (load : Word → Word) (read : Word → Index) :=
  let (_,used,size,counter,rows) := reference a.q
  Candidates.Inputs load read a.peers a.column {initial a.q with rows := rows} ∧
  load (a.topic+296) = size ∧ load a.topic = used ∧ load (a.drbg+32) = counter

/-- The caller discloses the topic, peer and control fields and, for a
    refill, the permutation of the active candidate list. -/
structure SamePublic (a b : Args) : Prop where
  peers : a.peers = b.peers
  column : a.column = b.column
  transfer : a.transfer = b.transfer
  list : a.list = b.list
  topic : a.topic = b.topic
  drbg : a.drbg = b.drbg
  scan : intake a.q = intake b.q
  degree : a.q.degree = b.q.degree
  ttl : a.q.ttl = b.q.ttl
  last : a.q.last = b.q.last
  flags : a.q.flags = b.q.flags
  subscribers : a.q.peers = b.q.peers
  mesh : a.q.mesh = b.q.mesh
  used : a.q.used = b.q.used
  order : (retained a.q).length < goal a.q → ∀ i, i < (pool a.q).length →
    Shuffle.order a.q.key a.q.counter (pool a.q).length i =
      Shuffle.order b.q.key b.q.counter (pool b.q).length i

end Libp2p.FanoutMaintain
