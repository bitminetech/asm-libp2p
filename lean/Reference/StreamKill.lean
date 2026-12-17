import Reference.StreamFree
import Reference.StreamFailed
import Reference.ShellEvent

namespace Libp2p.StreamKill

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  free : StreamFree.Request
  target : Word
  failure : StreamFailed.Input

abbrev Request.reset (q : Request) := q.free.reset
abbrev Request.kind (q : Request) := q.free.kind
def Request.handle (q : Request) := (q.free.generation <<< 32) ||| StreamFree.index q.free

def slot (q : Request) := word q.reset.slot
def flags (q : Request) := q.reset.flags
def extent (q : Request) := word q.failure.extent
def offset (q : Request) := word q.failure.offset
def count (q : Request) := word q.failure.count
def cursor (q : Request) := offset q + count q
def room (q : Request) := extent q - cursor q

/-- Reported application streams issue a reset unless both directions finished. A local open still negotiating the
application protocol reports the original tag and the supplied reason. -/
inductive Notice where
  | silent
  | reset
  | failed
  deriving DecidableEq

def notice (q : Request) :=
  if q.kind = 3 then
    if flags q &&& 128 = 0 then Notice.silent
    else if flags q &&& 80 = 80 then Notice.silent else Notice.reset
  else if q.kind = 0 ∧ flags q &&& 1 ≠ 0 ∧ q.target = 3 then Notice.failed
  else Notice.silent

def delivery (q : Request) :=
  match notice q with
  | .silent => Notice.silent
  | .reset => if room q < 24 then Notice.silent else Notice.reset
  | .failed => if room q < 32 then Notice.silent else Notice.failed

def record {M : Type} (write : M → Word → Word → M)
    (arg : Word) (q : Request) (size kind value : Word) (m : M) :=
  let a := arg + cursor q
  let m := write m (arg+16) (count q+size)
  write (write (write m a size) (a+8) kind) (a+16) value

def emit {M : Type} (write : M → Word → Word → M) (arg : Word) (q : Request) (m : M) :=
  match delivery q with
  | .silent => m
  | .reset => record write arg q 24 15 q.handle m
  | .failed => record write arg q 32 12 q.failure.tag
    (write m (arg+cursor q+24) q.failure.reason)

/-- Release the slot even when the action buffer is full. -/
def reference {M : Type} (write : M → Word → Word → M) (release : M → M)
    (arg : Word) (q : Request) (m : M) := release (emit write arg q m)

end Libp2p.StreamKill
