namespace Libp2p.AllocSlot

abbrev Word := BitVec 64

/-- State-relative table offset, words after the header and the packed headers in table order. -/
structure Request where
  offset : Nat
  payload : Nat
  heads : List Word

def stride (q : Request) := 8 * (q.payload + 1)
def extent (q : Request) := q.heads.length * stride q
def capacity : Nat := 1048576

def Valid (q : Request) : Prop :=
  0 < q.offset ∧ q.offset % 8 = 0 ∧ q.payload ≤ 209 ∧ q.heads.length ≤ capacity ∧
    q.offset + extent q < 2^64

def atIndex (q : Request) (idx : Nat) : Word := BitVec.ofNat 64 (q.offset + idx * stride q)
def InTable (q : Request) (off : Word) : Prop := ∃ i < q.heads.length, off = atIndex q i

def Owned (q : Request) (table out a : Word) : Prop :=
  (∃ i < extent q, a = table + BitVec.ofNat 64 q.offset + BitVec.ofNat 64 i) ∨
  (∃ i < 8, a = out + BitVec.ofNat 64 i)

def Writable (q : Request) (table out p : Word) : Prop :=
  p = out ∨ ∃ off, InTable q off ∧ ∃ i ≤ q.payload, p = table + off + BitVec.ofNat 64 (8*i)

def Fields (get : Word → Word) (request : Word) (q : Request) : Prop :=
  get request = BitVec.ofNat 64 q.offset ∧ get (request+8) = BitVec.ofNat 64 q.heads.length ∧
  get (request+16) = BitVec.ofNat 64 (stride q)

def Table (get : Word → Word) (state : Word) (q : Request) (off : Word) : List Word → Prop
  | [] => True
  | head :: tail => get (state + off) = head ∧ Table get state q (off + BitVec.ofNat 64 (stride q)) tail

def vacant (head : Word) := (head >>> 32) == 0
def nextHeader (head : Word) : Word :=
  ((head.setWidth 32 + 1#32).setWidth 64) ||| 0x100000000#64

def vacancy (q : Request) (off : Word) : List Word → Option (Word × Word)
  | [] => none
  | head :: tail => if vacant head then some (off,head) else vacancy q (off + BitVec.ofNat 64 (stride q)) tail

def clear {M : Type} (store : M → Word → Word → M) (row : Word) (m : M) : Nat → M
  | 0 => m
  | left+1 => clear store (row+8) (store m (row+8) 0) left

def allocate {M : Type} (store : M → Word → Word → M) (state out : Word) (q : Request)
    (m : M) (off head : Word) : M :=
  let row := state+off
  let initialized := store m row (nextHeader head)
  store (clear store row initialized q.payload) out off

def reference {M : Type} (store : M → Word → Word → M) (state out : Word) (q : Request) (m : M) : M :=
  match vacancy q (BitVec.ofNat 64 q.offset) q.heads with
  | none => store m out 0
  | some (off, head) => allocate store state out q m off head

def slots (q : Request) := q.heads.map vacant
def SameLayout (q r : Request) : Prop :=
  q.offset = r.offset ∧ q.payload = r.payload ∧ slots q = slots r

def fill {α : Type} (stop : List α) (visit : Word → List α) (row : Word) : Nat → List α
  | 0 => stop
  | n+1 => visit (row+8) ++ fill stop visit (row+8) n

def scan {α : Type} (stop : List α) (test : Word → List α)
    (advance : List α) (found : Word → List α) (step p : Word) : List Bool → List α
  | [] => stop
  | empty :: rest =>
    test p ++ (if empty then found p else advance ++ scan stop test advance found step (p + step) rest)

end Libp2p.AllocSlot
