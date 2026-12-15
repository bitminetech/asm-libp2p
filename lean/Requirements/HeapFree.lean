import Reference.HeapFree

namespace Libp2p.HeapFree

def Slot (q : Request) (off : Nat) : Prop := off % 8 = 0 ∧ off+8 ≤ q.extent
def Header (q : Request) (x : Nat) : Prop := x % 8 = 0 ∧ x+24 ≤ q.capacity

def Block.InHeap (b : Block) (q : Request) : Prop :=
  6 ≤ b.order ∧ b.order ≤ q.top ∧ b.pos % b.size = 0 ∧
    b.pos+b.size ≤ q.capacity ∧ Header q b.pos

def Free (q : Request) (k x : Nat) : Prop :=
  Block.InHeap ⟨x,k⟩ q ∧ q.tag x = freeTag k

def Linked (q : Request) (k x : Nat) : Prop :=
  Free q k x ∧
  (match q.prev x with
   | none => q.first k = some x
   | some p => Free q k p ∧ q.next p = some x ∧ p ≠ x) ∧
  (match q.next x with
   | none => True
   | some n => Free q k n ∧ q.prev n = some x ∧ n ≠ x) ∧
  (∀ p, q.prev x = some p → q.next x ≠ some p)

def stopFields (q : Request) (b : Block) : List Edit :=
  (if b.order = q.top then [] else [(q.start+b.buddy,q.tag b.buddy)]) ++
    [(head b.order,link (q.first b.order))]

def joinFields (q : Request) (b : Block) : List Edit :=
  [(q.start+b.buddy,q.tag b.buddy),
    (q.start+b.buddy+8,link (q.next b.buddy)),(q.start+b.buddy+16,link (q.prev b.buddy))]

/-- Only the metadata visible to the allocator is public. -/
def fields (q : Request) : Chain → List Edit
  | .stop b => stopFields q b
  | .join b rest => joinFields q b ++ fields q rest

def headerFields (q : Request) (b : Block) : List Edit :=
  [(1464,word q.start),(1472,word q.capacity),(usage,word q.used),(q.start+b.pos,word b.order)]

def inputFields (q : Request) : List Edit :=
  match q.block with
  | none => []
  | some b => headerFields q b ++ fields q (chain q b)

/-- Block headers and free-list links of distinct orders occupy distinct words.
The payload of an allocated block does not form part of any free list. -/
def Separate (xs ys : List Edit) := ∀ x ∈ xs, ∀ y ∈ ys, x.1 ≠ y.1

def Layout (q : Request) : Chain → Prop
  | .stop b => b.InHeap q ∧ (b.order ≠ q.top → Header q b.buddy) ∧
    (∀ x, q.first b.order = some x → Free q b.order x ∧ q.prev x = none ∧ x ≠ b.pos)
  | .join b rest => b.InHeap q ∧ Linked q b.order b.buddy ∧
      Separate (unlink q b) (fields q rest) ∧ Layout q rest

structure Valid (q : Request) : Prop where
  start : 1984 ≤ q.start
  aligned : q.start % 8 = 0
  lower : 16 ≤ q.top
  upper : q.top ≤ 40
  extent : q.extent < 2^64
  used : q.used ≤ q.capacity
  allocated : ∀ b, q.block = some b → b.InHeap q ∧ q.tag b.pos = word b.order ∧ b.size ≤ q.used
  layout : ∀ b, q.block = some b → Layout q (chain q b)

def Holds (load : Word → Word) (base : Word) (xs : List Edit) :=
  ∀ x ∈ xs, load (base+word x.1) = x.2
def Inputs (load : Word → Word) (base arg : Word) (q : Request) :=
  load arg = q.offset ∧ Holds load base (inputFields q)

/-- The chain follows exactly the free, equal-size siblings up to the first
unavailable sibling or the root. Each successful join increases the order. -/
inductive Maximal (q : Request) : Block → Chain → Prop
  | stop {b} (closed : ¬eligible q b) : Maximal q b (.stop b)
  | join {b rest} (free : eligible q b) (parent : Maximal q b.parent rest) :
      Maximal q b (.join b rest)

def Outcome (q : Request) : Prop :=
  (q.block = none → reference q = []) ∧
  (∀ b, q.block = some b → Maximal q b (chain q b) ∧
    (chain q b).depth+b.order = (chain q b).result.order ∧
    (chain q b).result.InHeap q ∧ ¬eligible q (chain q b).result ∧
    (reference q).head? = some (usage,word (q.used-b.size)) ∧
    (reference q).getLast? = some (head (chain q b).result.order,word (chain q b).result.pos)) ∧
  ∀ x ∈ reference q, Slot q x.1

end Libp2p.HeapFree
