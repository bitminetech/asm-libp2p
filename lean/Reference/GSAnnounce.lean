import Reference.GSSendSub

namespace Libp2p.GSAnnounce

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64
abbrev Entry := GSSendSub.Request

structure Request where
  start : Word
  topic : Word
  subscribe : Bool
  flags : Word
  size : Nat
  rows : List Entry

def decision (x : Entry) : Word :=
  GsReady.reference (x.push.tag.extractLsb' 32 32) x.push.flags x.push.outbound
def accessClass (x : Entry) := GsReady.readClass (x.push.tag.extractLsb' 32 32) x.push.flags

def prepare {M : Type} (write : M → Word → Word → M) (frame cursor : Word)
    (x : Entry) (xs : List Entry) (m : M) :=
  let m := write m (frame+88) cursor
  let m := write m (frame+24) (cursor+184)
  let m := write m (frame+32) (word xs.length)
  let m := write m (frame+96) x.topic
  let m := write m (frame+104) (GSSendSub.inner x)
  let m := write m (frame+112) (GSSendSub.flag (GSSendSub.wants x))
  write m (frame+120) (GSSendSub.flag (GSSendSub.sends x))

/-- Check each peer in table order. Only a ready peer receives the subscription. -/
def reference {M : Type} (write : M → Word → Word → M)
    (probe send : Entry → M → M) (frame : Word) : Word → List Entry → M → M
  | _, [], m => m
  | cursor, x::xs, m =>
    let m := probe x (prepare write frame cursor x xs m)
    reference write probe send frame (cursor+184) xs (if decision x = 0 then m else send x m)

end Libp2p.GSAnnounce
