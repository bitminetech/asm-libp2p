import Reference.IdxFind

namespace Libp2p.IdxDel

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Entry := IdxFind.Entry
abbrev Cell := BitVec 32

/-- The occupied prefix starts at the target home. The next cell must be vacant. -/
structure Request where
  slots : Nat
  stride : Nat
  target : Entry
  entries : List Entry

def bytes (e : Entry) :=
  (EthLib.Base.readBytes e.data 0 e.length (by simpa using e.fits)).toList

def home (q : Request) (e : Entry) : Nat := (Hash.digest (bytes e)).toNat % q.slots

def pos (q : Request) (i : Nat) := (home q q.target + i) % q.slots

def distance (slots a b : Nat) := if a ≤ b then b - a else slots - a + b

/-- Move an entry only if the hole occurs strictly earlier in its cyclic probe. -/
def crosses (slots hole cursor origin : Nat) :=
  decide (distance slots origin hole < distance slots origin cursor)

def cell (p : Word) (i : Nat) := p + word (i*4)
def row (p : Word) (q : Request) (e : Entry) := p + word (e.index*q.stride)
def value (e : Entry) : Cell := BitVec.ofNat 32 (e.index+1)

def repair {M : Type} (q : Request) (store : M → Word → Cell → M) (p : Word)
    (i hole : Nat) (m : M) : List Entry → M
  | [] => store m (cell p hole) 0
  | e :: es =>
    if crosses q.slots hole (pos q i) (home q e) then
      repair q store p (i+1) (pos q i) (store m (cell p hole) (value e)) es
    else repair q store p (i+1) hole m es

def erase {M : Type} (q : Request) (store : M → Word → Cell → M) (p : Word)
    (i : Nat) (m : M) : List Entry → M
  | [] => m
  | e :: es =>
    if e.index = q.target.index then repair q store p (i+1) (pos q i) m es
    else erase q store p (i+1) m es

def reference {M : Type} (q : Request) (store : M → Word → Cell → M) (p : Word) (m : M) :=
  erase q store p 0 m q.entries

def EntryAt (read : Word → Word) (byte : Word → BitVec 8) (p : Word) (q : Request) (e : Entry) :=
  read (row p q e) = word e.length ∧
  IdxFind.Stored byte (row p q e + 8) e.name

def TableAt (read : Word → Word) (get : Word → Cell) (byte : Word → BitVec 8)
    (index table : Word) (q : Request) (i : Nat) : List Entry → Prop
  | [] => get (cell index (pos q i)) = 0
  | e :: es => get (cell index (pos q i)) = value e ∧ EntryAt read byte table q e ∧
      TableAt read get byte index table q (i+1) es

def DataAt (read : Word → Word) (get : Word → Cell) (byte : Word → BitVec 8)
    (index arg table : Word) (q : Request) :=
  read arg = word q.slots ∧ read (arg+8) = word q.target.index ∧ read (arg+16) = word q.stride ∧
  EntryAt read byte table q q.target ∧ TableAt read get byte index table q 0 q.entries

end Libp2p.IdxDel
