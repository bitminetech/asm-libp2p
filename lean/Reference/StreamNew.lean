import Reference.AllocSlot
import Reference.StreamIndex

namespace Libp2p.StreamNew

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  streams : AllocSlot.Request
  extent : Nat
  connections : Nat
  owner : Nat
  count : Word
  peer : Word
  head : Word
  wire : Word
  flags : Word

def conn (q : Request) := word (q.connections + q.owner * 1680)

/-- A connection at its stream limit has no eligible slots. -/
def Request.table (q : Request) : AllocSlot.Request :=
  { q.streams with heads := if q.count.toNat < 256 then q.streams.heads else [] }

def selection (q : Request) := AllocSlot.vacancy q.table (word q.table.offset) q.table.heads
def slot (q : Request) : Word := ((selection q).getD (0,0)).1
def header (q : Request) := AllocSlot.nextHeader ((selection q).getD (0,0)).2
def index (q : Request) : Word := word (StreamIndex.slotIndex q.streams.offset (slot q).toNat)
def previous (q : Request) : Word := word q.streams.offset + q.head * 368

def populate {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let row := p + slot q
  let n := store m (row+8) (word q.owner)
  let n := store n (row+16) q.wire
  let n := store n (row+24) q.flags
  let n := store n (row+56) q.peer
  let n := store n (row+64) 262144
  let n := store n (row+72) 262144
  let n := store n (row+88) (-1)
  let n := store n (row+96) (-1)
  let n := store n (row+120) (-1)
  store n (row+112) q.head

def link {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let n := store m (p+conn q+1520) (index q)
  let n := store n (p+conn q+1528) (q.count+1)
  if q.head = -1 then n else store n (p+previous q+120) (index q)

def reference {M : Type} (store : M → Word → Word → M)
    (p out : Word) (q : Request) (m : M) :=
  let n := AllocSlot.reference store p out q.table m
  if slot q = 0 then n else link store p q (populate store p q n)

end Libp2p.StreamNew
