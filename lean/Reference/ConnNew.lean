import Reference.AllocSlot
import Reference.HeapAlloc

namespace Libp2p.ConnNew

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  table : AllocSlot.Request
  heap : HeapAlloc.Request
  flags : Word
  now : Word
  handshake : Word
  live : Word

def selection (q : Request) :=
  AllocSlot.vacancy q.table (word q.table.offset) q.table.heads

def slot (q : Request) : Word := ((selection q).getD (0,0)).1
def header (q : Request) := AllocSlot.nextHeader ((selection q).getD (0,0)).2
def rx (q : Request) : Word := ((HeapAlloc.reference q.heap).headD (none,0)).2
def quic (q : Request) := q.flags &&& 1024
def deadline (q : Request) := q.now + q.handshake
def needsHeap (q : Request) := slot q ≠ 0 ∧ quic q = 0
def offset (q : Request) : Word :=
  if quic q = 0 ∧ rx q = 0 then 0 else slot q

def publish {M : Type} (store : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let row := p + slot q
  let n := store m (row+8) q.flags
  let n := store n (row+16) (-1)
  let n := store n (row+1520) (-1)
  let n := store n (row+1464) (-1)
  let n := store n (row+1544) (-1)
  let n := store n (row+64) (deadline q)
  store n (p+1584) (q.live+1)

/-- The slot allocator installs DIALING in the high word. An unsuccessful TCP
allocation releases the slot while retaining its incremented generation. -/
def reference {M : Type} (store : M → Word → Word → M) (reserve buffer : M → M)
    (p out : Word) (q : Request) (m : M) :=
  let n := reserve m
  if slot q = 0 then n
  else if quic q ≠ 0 then publish store p q n
  else
    let a := buffer n
    if rx q = 0 then store (store a (p+slot q) (header q &&& 0xffffffff)) out 0
    else publish store p q (store a (p+slot q+128) (rx q))

end Libp2p.ConnNew
