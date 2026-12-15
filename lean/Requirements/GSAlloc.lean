import Reference.GSAlloc
namespace Libp2p.GSAlloc

def Slot (q : Request) (i : Nat) := i % 8 = 0 ∧ i+8 ≤ q.extent
def Header (q : Request) (pos : Nat) := pos % 8 = 0 ∧ pos+24 ≤ q.capacity
def Block (q : Request) (k pos : Nat) :=
  6 ≤ k ∧ k ≤ q.top ∧ pos % 8 = 0 ∧ pos + 2^k ≤ q.capacity

structure Valid (q : Request) : Prop where
  start : 1992 ≤ q.start
  aligned : q.start % 8 = 0
  lower : 16 ≤ q.top
  upper : q.top ≤ 40
  extent : q.extent < 2^64
  used : q.used ≤ q.capacity
  request : q.bytes < 2^64
  free : ∀ k, 6 ≤ k → k ≤ q.top → ∀ pos, q.first k = some pos →
    Block q k pos ∧ q.used + 2^k ≤ q.capacity ∧
    ∀ x, q.next pos = some x → Block q k x ∧ (x + 2^k ≤ pos ∨ pos + 2^k ≤ x)

structure Inputs (load : Word → Word) (p arg : Word) (q : Request) : Prop where
  request : load arg = word q.bytes
  start : load (p+1464) = word q.start
  capacity : load (p+1472) = word q.capacity
  used : load (p+1976) = word q.used
  first : ∀ k, 6 ≤ k → k ≤ q.top → load (p+word (head k)) = link (q.first k)
  next : ∀ k, 6 ≤ k → k ≤ q.top → ∀ pos, q.first k = some pos →
    load (p+word (q.start+pos+8)) = link (q.next pos)

def Available (q : Request) (k pos : Nat) :=
  6 ≤ k ∧ k ≤ q.top ∧ fits q k ∧ q.first k = some pos

def Outcome (q : Request) :=
  ((∀ k pos, ¬Available q k pos) ∧ reference q = [(none,0)]) ∨
  ∃ k pos target, Available q k pos ∧ 6 ≤ target ∧ target ≤ k ∧ fits q target ∧
    (∀ j, 6 ≤ j → j < target → ¬fits q j) ∧
    (∀ j, target ≤ j → j < k → q.first j = none) ∧
    q.used+2^target ≤ q.capacity ∧
    reference q = edits q (.take k pos) ++ (edits q (.init pos) ++ (divide target pos (k-target)).flatMap (edits q))

end Libp2p.GSAlloc
