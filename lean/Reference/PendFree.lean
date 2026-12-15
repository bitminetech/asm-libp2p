import Reference.HeapFree

namespace Libp2p.PendFree

abbrev Word := HeapFree.Word
abbrev word := HeapFree.word

structure Request where
  heap : HeapFree.Request
  slot : Nat

def record (p : Word) (q : Request) := p + word q.slot

/-- Invalidate the pending record without changing its generation. -/
def clear {M : Type} (store : M → Word → Word → M) (zero32 : M → Word → M)
    (p : Word) (q : Request) (m : M) :=
  zero32 (store m (record p q + 24) 0) (record p q + 4)

/-- The allocator consumes the old data offset, including the null case. -/
def reference {M : Type} (store : M → Word → Word → M) (zero32 : M → Word → M)
    (marshal : M → M) (p : Word) (q : Request) (m : M) :=
  HeapFree.expected store p q.heap (marshal (clear store zero32 p q m))

end Libp2p.PendFree
