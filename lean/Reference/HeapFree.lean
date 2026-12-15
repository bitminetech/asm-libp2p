namespace Libp2p.HeapFree

abbrev Word := BitVec 64
abbrev word (n : Nat) : Word := BitVec.ofNat 64 n
def nilLink : Word := -1
def link (pos : Option Nat) := pos.elim nilLink word
def flag : Word := 0x100000000
def freeTag (k : Nat) : Word := flag + word k
def head (k : Nat) : Nat := 1592 + 8*k
def usage : Nat := 1976

structure Block where
  pos : Nat
  order : Nat
  deriving DecidableEq

def Block.size (b : Block) := 2^b.order
def Block.buddy (b : Block) := b.pos ^^^ b.size
def Block.parent (b : Block) : Block := ⟨min b.pos b.buddy,b.order+1⟩

/-- All offsets in the lists are relative to the heap. The input word itself
is relative to the whole state and points just past the allocation header. -/
structure Request where
  start : Nat
  top : Nat
  used : Nat
  block : Option Block
  tag : Nat → Word
  next : Nat → Option Nat
  prev : Nat → Option Nat
  first : Nat → Option Nat

def Request.capacity (q : Request) := 2^q.top
def Request.extent (q : Request) := q.start + q.capacity
def Request.offset (q : Request) : Word := q.block.elim 0 (fun b => word (q.start + b.pos + 16))

/-- The public metadata determines the unique maximal chain of free siblings. -/
inductive Chain where
  | stop (block : Block)
  | join (block : Block) (rest : Chain)

def eligible (q : Request) (b : Block) : Prop :=
  b.order < q.top ∧ q.tag b.buddy = freeTag b.order

instance (q : Request) (b : Block) : Decidable (eligible q b) :=
  inferInstanceAs (Decidable (b.order < q.top ∧ q.tag b.buddy = freeTag b.order))

def collect (q : Request) (b : Block) : Nat → Chain
  | 0 => .stop b
  | n+1 => if eligible q b then .join b (collect q b.parent n) else .stop b

def chain (q : Request) (b : Block) := collect q b (q.top-b.order)

def Chain.result : Chain → Block
  | .stop b => b
  | .join _ rest => rest.result

def Chain.depth : Chain → Nat
  | .stop _ => 0
  | .join _ rest => 1 + rest.depth

abbrev Edit := Nat × Word

/-- Detach a free buddy. Repair both directions, or replace the head if it
has no predecessor. Clear its free bit but keep its order. -/
def unlink (q : Request) (b : Block) : List Edit :=
  let prev := q.prev b.buddy
  let next := q.next b.buddy
  [(q.start+b.buddy,word b.order),
   (prev.elim (head b.order) (fun x => q.start+x+8),link next)] ++
   next.elim [] (fun x => [(q.start+x+16,link prev)])

/-- Insert the maximally coalesced block before the old head. The first
payload word of the returned allocation is now available for the back link. -/
def insert (q : Request) (b : Block) : List Edit :=
  let old := q.first b.order
  [(q.start+b.pos,freeTag b.order),(q.start+b.pos+8,link old),(q.start+b.pos+16,nilLink)] ++
    old.elim [] (fun x => [(q.start+x+16,word b.pos)]) ++ [(head b.order,word b.pos)]

def edits (q : Request) : Chain → List Edit
  | .stop b => insert q b
  | .join b rest => unlink q b ++ edits q rest

def reference (q : Request) : List Edit :=
  match q.block with
  | none => []
  | some b => (usage,word (q.used-b.size)) :: edits q (chain q b)

def applyEdits {M : Type} (store : M → Word → Word → M) (state : Word)
    (m : M) (xs : List Edit) := xs.foldl (fun s x => store s (state + word x.1) x.2) m

def expected {M : Type} (store : M → Word → Word → M) (state : Word) (q : Request) (m : M) :=
  applyEdits store state m (reference q)

end Libp2p.HeapFree
