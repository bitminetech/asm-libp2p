import Reference.ConnNew
import Reference.ConnFree
import Reference.Handle
import Reference.ActionReserve

namespace Libp2p.OnAccepted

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

def offset (q : Request) := ConnNew.offset q.allocation
def row (p : Word) (q : Request) := p + offset q
def header (q : Request) := ConnNew.header q.allocation
def start (q : Request) := q.allocation.table.offset
def index (q : Request) := ((offset q).toNat - start q) / 1680
def handle (q : Request) := Handle.pack (index q) ((header q).setWidth 32)
def security (q : Request) : Word := 3#32 ++ (header q).setWidth 32

def action (q : Request) : ActionReserve.Request :=
  if offset q = 0 then ⟨q.size,24,q.count,1,3⟩ else ⟨q.size,24,q.count,2,2⟩
def room (q : Request) := q.size - (24 + q.count)
def cursor (a : Word) (q : Request) := a + (word q.count + 24)
def drop (q : Request) := offset q ≠ 0 ∧ room q < 32
instance (q : Request) : Decidable (drop q) := by unfold drop; infer_instance

def setup {M : Type} (write : M → Word → Word → M) (p : Word) (q : Request) (m : M) :=
  let r := row p q
  let n := write m (r+32) q.addr0
  let n := write n (r+40) q.addr1
  let n := write n (r+48) q.addr2
  let n := write n (r+56) q.addr3
  write n r (security q)

def refuse {M : Type} (write : M → Word → Word → M) (a : Word) (q : Request) (m : M) :=
  let d := cursor a q
  let n := write m d 24
  let n := write n (d+8) 3
  let n := write n (d+16) q.token
  write n (a+16) (word q.count + 24)

def adopt {M : Type} (write : M → Word → Word → M) (a : Word) (q : Request) (m : M) :=
  let d := cursor a q
  let n := write m d 32
  let n := write n (d+8) 2
  let n := write n (d+16) q.token
  let n := write n (d+24) (handle q)
  write n (a+16) (word q.count + 32)

/-- Start with the allocator's memory. Release includes the allocator-specific
    free-list edits after the new slot has been initialized. -/
def reference {M : Type} (write : M → Word → Word → M) (release : M → M)
    (p a : Word) (q : Request) (allocated : M) :=
  if offset q = 0 then
    if room q < 24 then allocated else refuse write a q allocated
  else
    let configured := setup write p q allocated
    if room q < 32 then release configured else adopt write a q configured

end Libp2p.OnAccepted
