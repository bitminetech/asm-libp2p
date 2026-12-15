namespace Libp2p.PromiseAdd

abbrev Word := BitVec 64
def free : Word := -1#64
def capacity : Nat := 1024
def tableBytes : Nat := 57344

/-- First three request words followed by a fixed 32-byte message ID and a delay. -/
structure Request where
  peer : Word
  now : Word
  length : Word
  id0 : Word
  id1 : Word
  id2 : Word
  id3 : Word
  delay : Word
  peers : List Word

def Valid (q : Request) : Prop :=
  q.peer ≠ free ∧ 1 ≤ q.length.toNat ∧ q.length.toNat ≤ 32 ∧ q.peers.length = capacity

def Request.word (q : Request) : Nat → Word
  | 0 => q.peer
  | 8 => q.now
  | 16 => q.length
  | 24 => q.id0
  | 32 => q.id1
  | 40 => q.id2
  | 48 => q.id3
  | _ => q.delay

def Fields (get : Word → Word) (request : Word) (q : Request) : Prop :=
  ∀ d : Nat, d % 8 = 0 → d < 64 → get (request + BitVec.ofNat 64 d) = q.word d

def Table (get : Word → Word) (first : Word) : List Word → Prop
  | [] => True
  | peer :: tail => get first = peer ∧ Table get (first + 56) tail

def vacancy (first : Word) : List Word → Option Word
  | [] => none
  | peer :: tail => if peer = free then some first else vacancy (first + 56) tail

def insert {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) : M :=
  let m := store m p q.peer
  let m := store m (p+8) (q.now + q.delay)
  let m := store m (p+16) q.length
  let m := store m (p+24) q.id0
  let m := store m (p+32) q.id1
  let m := store m (p+40) q.id2
  store m (p+48) q.id3

/-- A full table drops the offer. The first free slot receives the complete record. -/
def reference {M : Type} (store : M → Word → Word → M) (first : Word) (q : Request) (m : M) : M :=
  match vacancy first q.peers with
  | none => m
  | some p => insert store p q m

def record (table : Word) (idx : Nat) := table + BitVec.ofNat 64 (idx * 56)

def InTable (table p : Word) : Prop := ∃ i < capacity, p = record table i

def slots (q : Request) := q.peers.map (· == free)
def SameLayout (q r : Request) : Prop := slots q = slots r

def scan {α : Type} (stop : List α) (test : Word → List α)
    (advance : List α) (found : Word → List α) (p : Word) : List Bool → List α
  | [] => stop
  | vacant :: rest =>
    test p ++ (if vacant then found p else advance ++ scan stop test advance found (p + 56) rest)

end Libp2p.PromiseAdd
