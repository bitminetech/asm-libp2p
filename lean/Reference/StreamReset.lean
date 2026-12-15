import Reference.HeapFree

namespace Libp2p.StreamReset

abbrev Word := HeapFree.Word
abbrev word := HeapFree.word
abbrev Node := HeapFree.Request

structure Request where
  heap : Node
  nodes : List Node
  slot : Nat
  flags : Word

def front (q : Request) := q.slot + 88
def record (p : Word) (q : Request) := p + word q.slot
def resetFlags (w : Word) : Word := (w ||| 32) &&& (~~~128)

def finishState {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let a := record p q
  store (store (store m (a+96) (-1)) (a+104) 0) (a+24) (resetFlags q.flags)


def head : List Node → Word
  | [] => -1
  | h::_ => h.offset

def nextIndex (h : Node) := h.start + h.block.elim 0 HeapFree.Block.pos + 16

/-- Move ownership from the stream queue to the allocator one block at a time.
The implementation supplies the scratch stores for passing an offset by address. -/
def release {M : Type} (store : M → Word → Word → M)
    (marshal : M → Word → M) (p : Word) (q : Request) (h : Node) (xs : List Node) (m : M) :=
  HeapFree.expected store p h (marshal (store m (record p q+88) (head xs)) h.offset)

def reference {M : Type} (store : M → Word → Word → M)
    (marshal : M → Word → M) (p : Word) (q : Request) : List Node → M → M
  | [], m => finishState store p q m
  | h::xs, m => reference store marshal p q xs (release store marshal p q h xs m)

end Libp2p.StreamReset
