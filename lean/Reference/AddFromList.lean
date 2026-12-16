import Reference.MeshAdd

namespace Libp2p.AddFromList

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Entry := MeshAdd.Request

structure Request where
  topic : Nat
  now : Word
  size : Nat
  rows : List Entry

/-- The caller saves its progress before dispatching the next peer. -/
def prepare {M : Type} (write : M → Word → Word → M) (frame cursor : Word)
    (x : Entry) (xs : List Entry) (m : M) :=
  let m := write m (frame+24) (cursor+4)
  let m := write m (frame+32) (word xs.length)
  let m := write m (frame+48) (word x.peer)
  let m := write m (frame+56) (word x.topic)
  write m (frame+64) x.now

def reference {M : Type} (write : M → Word → Word → M) (join : Entry → M → M)
    (frame : Word) : Word → List Entry → M → M
  | _, [], m => m
  | cursor, x::xs, m =>
    reference write join frame (cursor+4) xs (join x (prepare write frame cursor x xs m))

end Libp2p.AddFromList
