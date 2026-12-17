import Reference.ConnNew
import Reference.ConnFree
import Reference.Handle
import Reference.ActionReserve

namespace Libp2p.OnDial

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

structure Request where
  allocation : ConnNew.Request
  release : ConnFree.Request
  size : Nat
  count : Nat
  token : Word
  addr0 : Word
  addr1 : Word
  addr2 : Word
  addr3 : Word
  idLen : Nat
  expected : Nat → BitVec 8
  transport : Word
  socket : Word

def offset (q : Request) := ConnNew.offset q.allocation
def row (p : Word) (q : Request) := p + offset q
def header (q : Request) := ConnNew.header q.allocation
def start (q : Request) := q.allocation.table.offset
def index (q : Request) := ((offset q).toNat - start q) / 1680
def handle (q : Request) := Handle.pack (index q) ((header q).setWidth 32)
def flags (q : Request) : Word := (q.transport <<< 10) + 1

def action (q : Request) : ActionReserve.Request :=
  if offset q = 0 then ⟨q.size,24,q.count,2,9⟩ else ⟨q.size,24,q.count,5,1⟩
def room (q : Request) := q.size - (24 + q.count)
def cursor (a : Word) (q : Request) := a + (word q.count + 24)
def drop (q : Request) := offset q ≠ 0 ∧ q.transport = 0 ∧ room q < 56
instance (q : Request) : Decidable (drop q) := by unfold drop; infer_instance

def fields {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let r := row p q
  let n := write (write m (r+24) q.token) (r+32) q.addr0
  let n := write n (r+40) q.addr1
  let n := write n (r+48) q.addr2
  let n := write n (r+56) q.addr3
  write n (r+72) (word q.idLen)

/-- Copy precisely the declared prefix. The allocator's zero tail stays intact. -/
def copyID {M : Type} (byte : M → Word → BitVec 8 → M) (p : Word) (q : Request) :
    Nat → M → M
  | 0, m => m
  | i+1, m => copyID byte p q i (byte m (row p q + 80 + word i) (q.expected i))

def setup {M : Type} (write : M → Word → Word → M) (byte : M → Word → BitVec 8 → M)
    (p : Word) (q : Request) (m : M) :=
  copyID byte p q q.idLen (fields write p q m)

def pending {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let r := row p q
  let n := write m (r+8) 3073
  write n (r+1672) q.socket

def failed {M : Type} (write : M → Word → Word → M) (a : Word) (q : Request) (m : M) :=
  let d := cursor a q
  let n := write m d 32
  let n := write n (d+8) 9
  let n := write n (d+16) q.token
  let n := write n (d+24) 4
  write n (a+16) (word q.count + 32)

def dial {M : Type} (write : M → Word → Word → M) (a : Word) (q : Request) (m : M) :=
  let d := cursor a q
  let n := write m d 56
  let n := write n (d+8) 1
  let n := write n (d+16) (handle q)
  let n := write n (d+24) q.addr0
  let n := write n (d+32) q.addr1
  let n := write n (d+40) q.addr2
  let n := write n (d+48) q.addr3
  write n (a+16) (word q.count + 56)

def reference {M : Type} (write : M → Word → Word → M) (byte : M → Word → BitVec 8 → M)
    (release : M → M) (p a : Word) (q : Request) (allocated : M) :=
  if offset q = 0 then
    if room q < 32 then allocated else failed write a q allocated
  else
    let configured := setup write byte p q allocated
    if q.transport = 0 then
      if room q < 56 then release configured else dial write a q configured
    else pending write p q configured

end Libp2p.OnDial
