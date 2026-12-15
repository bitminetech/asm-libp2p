namespace Libp2p.PromiseKeep

abbrev Word := BitVec 64
def free : Word := -1#64
def capacity : Nat := 1024
def tableBytes : Nat := 57344

abbrev Bytes := Nat → BitVec 8

structure Entry where
  peer : Word
  length : Word
  data : Bytes

structure Request where
  count : Nat
  data : Bytes
  entries : List Entry

def Valid (q : Request) : Prop :=
  1 ≤ q.count ∧ q.count ≤ 32 ∧ q.entries.length = capacity

def size (q : Request) : Word := BitVec.ofNat 64 q.count

def Fields (get : Word → Word) (byte : Word → BitVec 8) (request : Word) (q : Request) : Prop :=
  get request = size q ∧ ∀ i < q.count, byte (request + BitVec.ofNat 64 i + 8) = q.data i

def Table (get : Word → Word) (byte : Word → BitVec 8) (q : Request)
    (p : Word) : List Entry → Prop
  | [] => True
  | e :: tail => get p = e.peer ∧ get (p+16) = e.length ∧
    (∀ i < q.count, byte (p + BitVec.ofNat 64 i + 24) = e.data i) ∧ Table get byte q (p + 56) tail

inductive Tag where
  | vacant
  | other
  | checked (equal : Bool)
  deriving DecidableEq

def sameID (q : Request) (e : Entry) : Bool :=
  (List.range q.count).all fun i => q.data i == e.data i

def classify (q : Request) (e : Entry) : Tag :=
  if e.peer = free then .vacant else if e.length = size q then .checked (sameID q e) else .other

def sweep {M : Type} (store : M → Word → Word → M) (q : Request) (p : Word)
    (m : M) : List Entry → M
  | [] => m
  | e :: tail =>
    sweep store q (p+56) (if classify q e = .checked true then store m p free else m) tail

/-- Retire every active promise for the delivered ID, independently of its owner. -/
def reference {M : Type} (store : M → Word → Word → M) (first : Word) (q : Request) (m : M) : M :=
  sweep store q first m q.entries

def record (table : Word) (idx : Nat) := table + BitVec.ofNat 64 (idx * 56)

def InTable (table p : Word) : Prop := ∃ i < capacity, p = record table i

def slots (q : Request) := q.entries.map (classify q)
def SameLayout (q r : Request) : Prop := q.count = r.count ∧ slots q = slots r

def scan {α : Type} (stop : List α) (visit : Word → Tag → List α) (p : Word) : List Tag → List α
  | [] => stop
  | tag :: rest => visit p tag ++ scan stop visit (p + 56) rest

def compareBytes {α : Type} (stop : List α) (visit : Nat → List α) (i : Nat) : Nat → List α
  | 0 => stop
  | n+1 => visit i ++ compareBytes stop visit (i+1) n

end Libp2p.PromiseKeep
