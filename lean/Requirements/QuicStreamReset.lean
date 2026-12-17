import Reference.QuicStreamReset
import Requirements.StreamKill

namespace Libp2p.QuicStreamReset

structure Snapshot (q : Request) (l : QStreamOf.Lookup) : Prop where
  extent : q.extent = l.extent
  maps : l.map + l.geometry.count * 4 ≤ q.events.toNat
  handle : q.event.stream = l.handle
  count : q.count = word l.geometry.count
  key : q.key = word l.key
  index : q.index = word l.index.toNat
  live : q.live = word l.live.toNat
  id : q.id = l.id

structure Valid (q : Request) : Prop where
  capacity : QRoom.EventListCapacity q.event.header
  events : 2008 ≤ q.events.toNat ∧ q.events.toNat % 8 = 0
  bound : q.events.toNat + q.event.header.size.toNat ≤ q.extent
  beforeEvents : matched q → q.kill.free.extent ≤ q.events.toNat
  release : matched q → StreamKill.Valid q.kill
  reason : matched q → q.kill.failure.reason = 7
  selected : ∃ l : QStreamOf.Lookup, Snapshot q l ∧
    (matched q → q.kill.free.reset.slot = l.slot ∧ q.kill.free.extent = l.map)

/-- The bounded snapshot fields come from the initialized map and row. -/
def Source (read : Word → Word) (read32 : Word → BitVec 32) (state : Word) (q : Request) :=
  ∃ l : QStreamOf.Lookup, Snapshot q l ∧
    read (state+1312) = word l.geometry.start ∧ read (state+1488) = word l.map ∧
    (l.key < l.geometry.count → read32 (state+word l.mapWord) = l.index) ∧
    (l.key < l.geometry.count → l.index.toNat < l.geometry.count →
      read32 (state+word l.slot+4) = l.live ∧
      (l.live ≠ 0 → read (state+word l.slot+16) = l.id)) ∧
    (matched q → q.kill.free.reset.slot = l.slot ∧ q.kill.free.extent = l.map)

def Inputs (read : Word → Word) (state request : Word) (q : Request) :=
  read (state+1320) = q.count ∧ read (request+184) = q.key ∧
  (q.key < q.count → read (request+192) = q.index) ∧
  (q.key < q.count → q.index < q.count → read (request+200) = q.live) ∧
  (q.key < q.count → q.index < q.count → q.live ≠ 0 →
    read (request+208) = q.id ∧ read (request+176) = q.event.stream) ∧
  (matched q → read (state+1504) = q.events ∧ read (atList state q) = q.event.header.size ∧
    read (atList state q+16) = used q)

def Outcome (q : Request) :=
  (∀ l, Snapshot q l → (matched q ↔ l.result ≠ 0)) ∧
  (∀ {M : Type} (write : M → Word → Word → M) (p : Word) (m : M),
    notify write p q m = match QReset.reference q.event with
      | none => m
      | some change =>
        let a := atList p q + word change.offset
        let m := write m (atList p q+16) (word change.count)
        let m := write (write m a change.record.size) (a+8) change.record.kind
        write (write m (a+16) change.record.stream) (a+24) change.record.code) ∧
  (matched q → q.kill.failure.reason = 7 ∧ StreamKill.Outcome q.kill)

end Libp2p.QuicStreamReset
