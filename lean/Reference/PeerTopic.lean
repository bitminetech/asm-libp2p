import Reference.ActionReserve
import Reference.Handle

namespace Libp2p.PeerTopic

abbrev Word := BitVec 64
abbrev Byte := BitVec 8
abbrev word := BitVec.ofNat 64

structure Request where
  extent : Nat
  offset : Nat
  count : Nat
  index : Nat
  generation : BitVec 32
  subscribed : Word
  bytes : List Byte

def Request.n (q : Request) := q.bytes.length
def Request.payload (q : Request) (i : Nat) : Byte := q.bytes[i]?.getD 0
def Request.handle (q : Request) := Handle.pack q.index q.generation
def Request.action (q : Request) : ActionReserve.Request :=
  ⟨q.extent,q.offset,q.count,3 + (q.n+7)/8,19⟩

def cursor (q : Request) := q.offset + q.count
def size (q : Request) := 40 + (q.n + 7) / 8 * 8
def room (q : Request) := q.extent - cursor q
def fits (q : Request) := size q ≤ room q
instance (q : Request) : Decidable (fits q) := by unfold fits; infer_instance

def status (q : Request) : Word := ActionReserve.status q.action
def dest (p : Word) (q : Request) := p + word (cursor q)
def tail (p : Word) (q : Request) := dest p q + (word (size q) - 8)
def displacement (i : Nat) := word i

def fill {M : Type} (q : Request) (put : M → Word → Byte → M)
    (p : Word) (i : Nat) (m : M) : Nat → M
  | 0 => m
  | n+1 => fill q put p (i+1) (put m (p + displacement i) (q.payload i)) n

def header {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let d := dest p q
  let m := store m (p+16) (word (q.count+size q))
  let m := store m d (word (size q))
  let m := store m (d+8) 19
  let m := store m (d+16) q.handle
  let m := store m (d+24) q.subscribed
  let m := store m (tail p q) 0
  store m (d+32) (word q.n)

def reference {M : Type} (put : M → Word → Byte → M) (store : M → Word → Word → M)
    (p : Word) (q : Request) (m : M) :=
  if fits q then fill q put (dest p q+40) 0 (header store p q m) q.n else m

end Libp2p.PeerTopic
