import Reference.GSRpc
import Requirements.GSAlloc

namespace Libp2p.GSRpc

structure Valid (q : Request) : Prop where
  heap : GSAlloc.Valid q.heap
  field : q.field = 1 ∨ q.field = 2 ∨ q.field = 3 ∨ q.field = 10
  bytes : q.heap.bytes = total q

structure Inputs (load : Word → Word) (p a : Word) (q : Request) : Prop where
  length : load (a+16) = q.length
  field : load (a+24) = q.field
  start : load (p+1464) = word q.heap.start
  capacity : load (p+1472) = word q.heap.capacity
  used : load (p+1976) = word q.heap.used
  first : ∀ k, 6 ≤ k → k ≤ q.heap.top → load (p+word (GSAlloc.head k)) = GSAlloc.link (q.heap.first k)
  next : ∀ k, 6 ≤ k → k ≤ q.heap.top → ∀ pos, q.heap.first k = some pos →
    load (p+word (q.heap.start+pos+8)) = GSAlloc.link (q.heap.next pos)

def Outcome (q : Request) :=
  GSAlloc.Outcome q.heap ∧ total q = (header q).length + q.length.toNat ∧
    ((chunk q = 0 ∧ place q = 0 ∧ ∀ k pos, ¬GSAlloc.Available q.heap k pos) ∨
      (chunk q ≠ 0 ∧ (place q).toNat = (chunk q).toNat + 24 + (header q).length ∧
        (place q).toNat + q.length.toNat ≤ q.heap.extent))

def steps {α : Type} (more last : List α) : Nat → List α
  | 0 => []
  | 1 => last
  | n+2 => more ++ steps more last (n+1)

def writes {α : Type} (more last : Word → List α) (a : Word) : Nat → List α
  | 0 => []
  | 1 => last a
  | n+2 => more a ++ writes more last (a+1) (n+1)

end Libp2p.GSRpc
