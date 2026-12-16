import Reference.StreamNew

namespace Libp2p.StreamNew

structure Valid (q : Request) : Prop where
  table : AllocSlot.Valid q.streams
  layout : q.streams.payload = 45
  start : 2008 ≤ q.connections
  aligned : q.connections % 8 = 0
  owner : q.owner < 2^32
  before : q.connections + (q.owner+1)*1680 ≤ q.streams.offset
  cap : q.extent ≤ 2^64
  storage : q.streams.offset + AllocSlot.extent q.streams ≤ q.extent
  count : q.count.toNat ≤ 256
  flags : q.flags = 0 ∨ q.flags = 1
  head : q.head = -1 ∨ (q.head.toNat < q.streams.heads.length ∧
    ∃ w, q.streams.heads[q.head.toNat]? = some w ∧ AllocSlot.vacant w = false)

structure Inputs (load : Word → Word) (p arg : Word) (q : Request) : Prop where
  connection : load arg = conn q
  wire : load (arg+8) = q.wire
  flags : load (arg+16) = q.flags
  base : load (p+1296) = word q.connections
  start : load (p+1312) = word q.streams.offset
  count : load (p+1320) = word q.streams.heads.length
  peer : load (p+conn q+16) = q.peer
  head : load (p+conn q+1520) = q.head
  live : load (p+conn q+1528) = q.count
  rows : AllocSlot.Table load p q.streams (word q.streams.offset) q.streams.heads

def Outcome (q : Request) :=
  (slot q = 0 ↔ selection q = none) ∧
  (q.count.toNat = 256 → slot q = 0) ∧
  (slot q ≠ 0 → AllocSlot.InTable q.streams (slot q) ∧ header q >>> 32 = 1 ∧
    (index q).toNat < q.streams.heads.length ∧ (q.count+1).toNat ≤ 256)

end Libp2p.StreamNew
