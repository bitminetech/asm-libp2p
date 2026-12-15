import Reference.HeapFree

namespace Libp2p.FreeKept

abbrev Word := HeapFree.Word
abbrev word := HeapFree.word
abbrev Node := HeapFree.Request

structure Request where
  heap : Node
  nodes : List Node

def kept : Nat := 1984

def head : List Node → Word
  | [] => 0
  | h::_ => h.offset

def nextIndex (h : Node) := h.start + h.block.elim 0 HeapFree.Block.pos + 8

/-- Move ownership from the retained list to the allocator one block at a time.
The implementation supplies the scratch stores for passing an offset by address. -/
def release {M : Type} (store : M → Word → Word → M)
    (marshal : M → Word → M) (p : Word) (h : Node) (xs : List Node) (m : M) :=
  HeapFree.expected store p h (marshal (store m (p+word kept) (head xs)) h.offset)

def reference {M : Type} (store : M → Word → Word → M)
    (marshal : M → Word → M) (p : Word) : List Node → M → M
  | [], m => m
  | h::xs, m => reference store marshal p xs (release store marshal p h xs m)

end Libp2p.FreeKept
